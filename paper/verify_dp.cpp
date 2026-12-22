// Independent check of scores and equality cases for the signed-tree note.
// c++ -std=c++17 -O3 verify_dp.cpp -o verify_dp && ./verify_dp 80
// No graph libraries. The parameter must lie in [2,80].
// Counts are for ordered rooted trees with signs, up to ordered rooted isomorphism.
// Every nontrivial such tree decomposes uniquely by its LAST root branch.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <vector>
using namespace std;

constexpr int MAX_N=80, O=MAX_N;
using Hist=array<unsigned char,2*MAX_N+1>;
using Count=uint64_t;
constexpr Count INF=numeric_limits<Count>::max();
// Saturation cannot change a final count strictly below INF. Reject saturation
// in any reported total. Every operation on a retained count is monotone.
Count add(Count a,Count b){return INF-a < b ? INF : a+b;}
Count mul(Count a,Count b){return a && INF/a < b ? INF : a*b;}
struct Cost {int w; Count ways;};
struct State {Hist h; int w,lo,hi; Count ways;};
int best[MAX_N+1];

Count choose(int n,int k){
    Count v=1;
    for(int i=1;i<=k;i++)v=v*(n-i+1)/i;
    return v;
}
// An attained score used only as a ceiling. We compare counts afterwards.
Cost predicted(int n){
    Cost ans{n*n/4,2u*(n-1)};
    if(n<29)return ans;
    for(int k=1;k<=n/2;k++){
        int q=(n-1-k)/k,r=(n-1-k)%k;
        int w=k*(n-k)+k*q*(q-1)+2*q*r+(k-1)*(k-1)/2;
        if(w>ans.w)continue;
        if(w<ans.w)ans={w,0};
        // Only k with score <= path can reach this line. Evaluate the count
        // only for balanced branches with at least two leaves apiece.
        if(q<2 || k<3 || k>20)abort();
        Count signs=choose(k,k/2)*(1+k%2);
        Count x=2*(n-1)*choose(k,r)*signs;
        if(x%k)abort();
        ans.ways+=x/k;
    }
    return ans;
}
int main(int argc,char **argv){
    int limit=argc>1?atoi(argv[1]):39;
    if(limit<2 || limit>MAX_N)return 2;
    best[1]=0;
    cout<<"n,minimum,ordered_signed_minimizers,states,transitions"<<endl;
    for(int n=2;n<=limit;n++){
        const Cost prediction=predicted(n);
        const int cap=prediction.w;
        vector<vector<State>> D(n+1);
        Hist one{};one[O]=1;
        D[1].push_back({one,0,O,O,1});
        long long transitions=0,states=1;
        for(int s=2;s<=n;s++){
            map<Hist,Cost> costs;
            for(int j=1;j<s;j++)for(const State &l:D[s-j])for(const State &r:D[j]){
                for(int sign: {-1,1}){
                    ++transitions;
                    int w=l.w+r.w;
                    for(int i=l.lo;i<=l.hi;i++)for(int k=r.lo;k<=r.hi;k++)
                        w+=l.h[i]*r.h[k]*abs(i+k-2*O+sign);
                    if(w+best[n-s+1]>cap)continue;
                    Hist h=l.h;
                    for(int k=r.lo;k<=r.hi;k++)h[k+sign]+=r.h[k];
                    int lo=min(l.lo,r.lo+sign), hi=max(l.hi,r.hi+sign);
                    // The remainder including the root has n-s+1 vertices.
                    // Each external vertex pays at least the minimum absolute
                    // deviation of this state's nonroot sums, attained at a median.
                    int count=0,median=lo;
                    for(;median<=hi;median++){
                        count+=h[median]-(median==O);
                        if(2*count>=s-1)break;
                    }
                    int deviation=0;
                    for(int i=lo;i<=hi;i++)deviation+=(h[i]-(i==O))*abs(i-median);
                    if(w+best[n-s+1]+(n-s)*deviation>cap)continue;
                    Count ways=mul(l.ways,r.ways);
                    auto p=costs.emplace(h,Cost{w,ways});
                    if(!p.second){
                        Cost &old=p.first->second;
                        if(w<old.w)old={w,ways};
                        else if(w==old.w)old.ways=add(old.ways,ways);
                    }
                }
            }
            for(const auto &item:costs){
                auto &h=item.first;
                // All sums between the extreme values occur along root paths.
                int lo=O,hi=O;
                while(h[lo-1])--lo;
                while(h[hi+1])++hi;
                D[s].push_back({h,item.second.w,lo,hi,item.second.ways});
            }
            states+=D[s].size();
        }
        best[n]=numeric_limits<int>::max();
        Count total=0;
        for(auto &t:D[n]){
            if(t.w<best[n]){best[n]=t.w;total=0;}
            if(t.w==best[n])total=add(total,t.ways);
        }
        cout<<n<<","<<best[n]<<","<<total<<","<<states<<","<<transitions<<endl;
        if(total==INF || best[n]!=prediction.w || total!=prediction.ways){
            cerr<<"Mismatch at n="<<n<<", expected "<<prediction.w<<" and "<<prediction.ways<<endl;
            return 1;
        }
    }
}
