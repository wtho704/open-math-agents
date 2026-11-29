#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

#ifndef GRID_MAX_CELLS
#define GRID_MAX_CELLS 144
#endif
constexpr int max_cells = GRID_MAX_CELLS;
struct Box {
    std::array<int16_t, max_cells> lo{}, hi{};
};
struct Counter {
    int h, w, cap, cells;
    std::array<std::array<int, 4>, max_cells> adjacent{};
    std::array<int, max_cells> degree{}, edge_distance{};
    uint64_t nodes = 0, leaves = 0;
    std::vector<uint64_t> by_corner;

    Counter(int height, int width, int lap_bound)
      : h(height), w(width), cap(lap_bound), cells(h*w), by_corner(h*w+2,0) {
        if (cells > max_cells || std::min(h,w)<1) std::exit(2);
        for (int i=0; i<h; ++i) for (int j=0; j<w; ++j) {
            int v = i*w+j;
            edge_distance[v] = std::min(i+1,h-i)+std::min(j+1,w-j);
            for (auto [di,dj] : {std::pair{-1,0},std::pair{1,0},std::pair{0,-1},std::pair{0,1}}) {
                int x=i+di, y=j+dj;
                if (0<=x && x<h && 0<=y && y<w) adjacent[v][degree[v]++] = x*w+y;
            }
        }
    }

    void visit(Box box, int changed) {
        nodes++;
        std::array<int, max_cells+1> queue;
        std::array<bool, max_cells> pending{};
        int front=0,back=0;
        auto enqueue = [&](int i) {
            if (!pending[i]) {
                queue[back]=i; back=(back+1)%(max_cells+1); pending[i]=true;
            }
        };
        auto refresh = [&](int i) {
            enqueue(i);
            for(int n=0;n<degree[i];++n) enqueue(adjacent[i][n]);
        };
        auto tighten = [&](int i, int l, int u) {
            l=std::max(l, int(box.lo[i])); u=std::min(u,int(box.hi[i]));
            if (l>u) return false;
            if (l!=box.lo[i] || u!=box.hi[i]) {
                box.lo[i]=l; box.hi[i]=u; refresh(i);
            }
            return true;
        };
        if (changed<0) for(int i=0;i<cells;i++) enqueue(i); else refresh(changed);
        while (front!=back) {
            int v=queue[front];front=(front+1)%(max_cells+1);pending[v]=false;
            int s=0,t=0;
            for(int n=0;n<degree[v];n++) {int i=adjacent[v][n];s+=box.lo[i];t+=box.hi[i];}
            if (!tighten(v, (s+3)/4,(t+cap)/4)) return;
            for(int n=0;n<degree[v];n++){
                int i=adjacent[v][n];
                if (!tighten(i,4*box.lo[v]-cap-t+box.hi[i],4*box.hi[v]-s+box.lo[i])) return;
            }
        }
        int split=-1, best=1000000;
        for(int i=0;i<cells;i++){
            int len=box.hi[i]-box.lo[i];
            int cost=1000*len+edge_distance[i];
            if(len>0 && cost<best){best=cost;split=i;}
        }
        if(split<0){
            // Check every leaf independently against the original inequalities.
            for(int i=0;i<cells;i++){
                int d=4*box.lo[i];
                for(int j=0;j<degree[i];j++)d-=box.lo[adjacent[i][j]];
                if (d<0 || d>cap) std::abort();
            }
            leaves++; by_corner.at(box.lo[0])++; return;
        }
        int upper=box.hi[split], cut=(box.lo[split]+upper)/2;
        box.hi[split]=cut; visit(box,split);
        box.hi[split]=upper; box.lo[split]=cut+1; visit(box,split);
    }
    void run() {
        Box b;
        auto ridge = [](int side, int coordinate) {
            int sum=0;
            for(int k=1;k<=side/2;k++) sum+=std::min({coordinate,side+1-coordinate,k});
            return sum;
        };
        for(int i=0;i<h;i++) for(int j=0;j<w;j++) {
            if(cap==2) b.hi[i*w+j]=std::min(ridge(h,i+1),ridge(w,j+1));
            else b.hi[i*w+j]=(cap+1)/2*std::min((i+1)*(h-i),(j+1)*(w-j));
        }
        auto start=std::chrono::steady_clock::now(); visit(b,-1);
        std::cout<<h<<" "<<w<<" "<<cap<<" count "<<leaves<<" nodes "<<nodes<<" corner";
        for (unsigned i=0;i<by_corner.size();++i) if (by_corner[i]) std::cout<<" "<<i<<"="<<by_corner[i];
        std::cout<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    }
};
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    Counter(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3])).run();
}
