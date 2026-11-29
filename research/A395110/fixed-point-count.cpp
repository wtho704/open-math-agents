#include <array>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <cstdint>
#include <iostream>

// Square fields are fixed points of a monotone map. Both iterations below
// use only the ceiling-average equation, including on pinned sites.
constexpr int side = 14;
using Grid = std::array<std::array<int16_t,side>,side>;
struct Search {
    int n;
    uint64_t solutions=0, nodes=0;
    std::array<uint64_t,side> corners{};
    void visit(Grid lower, Grid upper) {
        nodes++;
        bool again;
        do {
            again=false;
            for(int i=n;i>0;i--) for(int j=1;j<=n;j++){
                int new_lo=(3+lower[i-1][j]+lower[i+1][j]+lower[i][j-1]+lower[i][j+1])/4;
                int new_hi=(3+upper[i-1][j]+upper[i+1][j]+upper[i][j-1]+upper[i][j+1])/4;
                if(new_lo>upper[i][j] || new_hi<lower[i][j])return;
                if(new_lo>lower[i][j]){lower[i][j]=new_lo; again=true;}
                if(new_hi<upper[i][j]){upper[i][j]=new_hi; again=true;}
            }
        } while(again);
        int x=0,y=0,score=1000000;
        // Reverse lexicographic ties give a different search from the five-cell bounds.
        for(int j=n;j>=1;j--)for(int i=1;i<=n;i++){
            int len=upper[i][j]-lower[i][j];
            int s=100*len + std::min(i,n+1-i)+std::min(j,n+1-j);
            if(len>0 && s<score){score=s;x=i;y=j;}
        }
        if(x==0){solutions++;corners.at(lower[1][1])++;return;}
        int hi=upper[x][y],lo=lower[x][y];
        // Split into *singletons* and retain the complete fixed-point brackets at each child.
        for(int val=hi;val>=lo;val--){lower[x][y]=upper[x][y]=val;visit(lower,upper);}
    }
    void run() {
        Grid lower{},upper{};
        for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)upper[i][j]=2*i*(n+1-i);
        auto start=std::chrono::steady_clock::now();
        visit(lower,upper);
        std::cout<<n<<" count "<<solutions<<" nodes "<<nodes<<" corner";
        for(int k=0;k<side;k++)if(corners[k])std::cout<<" "<<k<<"="<<corners[k];
        std::cout<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int n=std::atoi(argv[1]);if(n<1 || n+2>side)return 2;
    Search s{n};s.run();
}
