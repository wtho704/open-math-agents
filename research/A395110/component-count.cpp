#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>

// Exact sum over a branching variable, exact product over independent constraint components.
// Bounds are normalized after every pass so equivalent subproblems share a cache entry.
struct Term { int var, coef; };
struct Rule {
    int lo, hi, size=0;
    std::array<Term,5> terms{};
    void add(int j,int c){terms[size++]={j,c};}
};
struct Model { std::vector<int> hi; std::vector<Rule> rules; };
struct Union {
    std::vector<int> p;
    explicit Union(int n):p(n){std::iota(p.begin(),p.end(),0);}
    int find(int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
    void merge(int a,int b){p[find(a)]=find(b);}
};
using Count=unsigned long long;
int floordiv(int a,int q){return a<0 ? -((-a+q-1)/q) : a/q;}
int ceildiv(int a,int q){return -floordiv(-a,q);}
struct Solver {
    uint64_t calls=0,hits=0,partitions=0,stored=0;
    std::unordered_map<std::string,Count> memo;
    static constexpr size_t byte_limit=220*1024*1024;

    // Clip every interval to the range allowed by each incident signed linear form.
    bool propagate(const Model& m, std::vector<int>& low, std::vector<int>& high){
        bool dirty=true;
        while(dirty){
            dirty=false;
            for (const Rule& r:m.rules){
                int minsum=0,maxsum=0;
                for(int k=0;k<r.size;k++){auto [x,c]=r.terms[k];minsum+=c*(c>0?low[x]:high[x]);maxsum+=c*(c>0?high[x]:low[x]);}
                if(maxsum<r.lo || minsum>r.hi)return false;
                for(int k=0;k<r.size;k++){
                    auto [x,c]=r.terms[k];int l=low[x],u=high[x];
                    int min_other=minsum-c*(c>0?l:u),max_other=maxsum-c*(c>0?u:l);
                    if(c>0){l=std::max(l,ceildiv(r.lo-max_other,c));u=std::min(u,floordiv(r.hi-min_other,c));}
                    else{l=std::max(l,ceildiv(min_other-r.hi,-c));u=std::min(u,floordiv(max_other-r.lo,-c));}
                    if(l>u)return false;
                    if(l!=low[x] || u!=high[x]){dirty=true;low[x]=l;high[x]=u;}
                }
            }
        }
        return true;
    }
    std::string key(const Model& m) {
        std::string s;
        auto put=[&](int x){uint16_t v=static_cast<uint16_t>(x);s.push_back(char(v&255));s.push_back(char(v>>8));};
        put(m.hi.size());for(int u:m.hi)put(u);
        for(const Rule &r:m.rules){put(r.lo);put(r.hi);s.push_back(char(r.size));for(int k=0;k<r.size;k++){put(r.terms[k].var);s.push_back(char(r.terms[k].coef));}}
        return s;
    }
    Count connected(const Model& m){
        int n=m.hi.size();
        if(n==1 && m.rules.empty())return m.hi[0]+1;
        bool cache=n<=60;
        std::string code;
        if(cache){code=key(m);auto it=memo.find(code);if(it!=memo.end()){hits++;return it->second;}}
        std::vector<int> degree(n);
        for(const Rule&r:m.rules)for(int k=0;k<r.size;k++)degree[r.terms[k].var]+=r.size;
        int x=0;
        for(int i=1;i<n;i++){
            if(m.hi[i]<m.hi[x] || (m.hi[i]==m.hi[x] && degree[i]>degree[x]))x=i;
        }
        Count count=0;
        for(int v=0;v<=m.hi[x];v++){
            std::vector<int> low(n),high=m.hi;low[x]=high[x]=v;count+=solve(m,low,high);
        }
        if(cache && stored+code.size()+100<byte_limit){stored+=code.size()+100;memo.emplace(std::move(code),count);}
        return count;
    }
    Count solve(const Model& m,std::vector<int>& low,std::vector<int>& high){
        calls++;
        if(!propagate(m,low,high))return 0;
        int n=low.size();std::vector<int> id(n,-1);
        Model core;
        for(int i=0;i<n;i++)if(low[i]<high[i]){id[i]=core.hi.size();core.hi.push_back(high[i]-low[i]);}
        if(core.hi.empty())return 1;
        Union groups(core.hi.size());
        for(const Rule &r:m.rules){
            int shift=0,mn=0,mx=0;Rule q{};
            for(int k=0;k<r.size;k++){
                auto [x,c]=r.terms[k];shift+=c*low[x];
                if(id[x]<0)continue;
                int i=id[x];q.add(i,c);mn+=std::min(0,c*core.hi[i]);mx+=std::max(0,c*core.hi[i]);
            }
            q.lo=std::max(mn,r.lo-shift);q.hi=std::min(mx,r.hi-shift);
            if(q.lo>q.hi)return 0;
            if(q.lo==mn && q.hi==mx)continue;
            for(int i=1;i<q.size;i++)groups.merge(q.terms[0].var,q.terms[i].var);
            core.rules.push_back(q);
        }
        int size=core.hi.size();
        std::vector<int> which(size,-1),inside(size),part(size);
        std::vector<Model> comps;
        for(int i=0;i<size;i++){
            int root=groups.find(i);if(which[root]<0){which[root]=comps.size();comps.emplace_back();}
            int g=which[root];part[i]=g;inside[i]=comps[g].hi.size();comps[g].hi.push_back(core.hi[i]);
        }
        if(comps.size()==1)return connected(core);
        partitions++;
        for(Rule r:core.rules){int g=part[r.terms[0].var];for(int k=0;k<r.size;k++)r.terms[k].var=inside[r.terms[k].var];comps[g].rules.push_back(r);}
        Count product=1;for(const Model& sub:comps){product*=connected(sub);if(!product)break;}
        return product;
    }
};
int main(int argc,char** argv){
    if(argc!=3)return 2;int n=std::atoi(argv[1]),cap=std::atoi(argv[2]);if(n<1||n>14||cap<1||cap>3)return 2;
    Model m;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        m.hi.push_back(2*(i+1)*(n-i));
        Rule r{0,cap};r.add(i*n+j,4);
        for(auto [a,b]:{std::pair{i+1,j},std::pair{i-1,j},std::pair{i,j-1},std::pair{i,j+1}})
            if(0<=a && a<n && 0<=b && b<n)r.add(a*n+b,-1);
        m.rules.push_back(r);
    }
    std::vector<int> low(n*n),high=m.hi;
    Solver s;auto start=std::chrono::steady_clock::now();Count answer=s.solve(m,low,high);
    std::cout<<n<<" "<<cap<<" count "<<answer<<" nodes "<<s.calls<<" hits "<<s.hits<<" product_nodes "<<s.partitions
             <<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
}
