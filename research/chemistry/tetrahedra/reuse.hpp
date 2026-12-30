// Added for replay by bigdog69-lab with Codex. The original functions
// are unchanged. A cache key identifies the function and every binary
// input, retaining both signed zeros. Each thread has private tables.
#include <bit>
#include <type_traits>
#include <cstdint>
#include <vector>
#include <cassert>
static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
static_assert(sizeof(Iv)==16 && std::is_trivially_copyable_v<Iv>);
template<int Tag,class F,class... Args>
auto saved(F f, const Args&... args) {
    constexpr int N=(sizeof(Args)+...)/8;
    constexpr int M=1<<15;
    using Key=std::array<uint64_t,N>;
    using Result=decltype(f());
    struct Entry {Key key; Result value; bool live=false;};
    static thread_local std::vector<Entry> store(M);
    Key key;
    char* raw=reinterpret_cast<char*>(key.data());
    auto pack=[&](const auto& a) {
        static_assert(sizeof(a)==8 || sizeof(a)==16);
        std::memcpy(raw,&a,sizeof(a)); raw+=sizeof(a);
    };
    (pack(args),...);
    uint64_t h=0;
    for(auto v:key) h=(h^v)*0x9e3779b97f4a7c15ULL;
    auto& row=store[(h^(h>>32)^(h>>49))&(M-1)];
    if(row.live && row.key==key) return row.value;
    Result value=f();
    if(!std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)) {
        row.key=key;
        row.value=value;
        row.live=true;
    }
    return value;
}
static void range_H(const Iv& r,const Iv& R,const Iv& x,const Iv& y,const Iv& u,const Iv& v,
                    double& dl,double& dh,double& sl,double& sh) {
    auto q=saved<0>([&]{
        std::array<double,4> a;
        feup::dH_dd_ds_iv(r,R,x,y,u,v,a[0],a[1],a[2],a[3]);
        return a;
    },r,R,x,y,u,v);
    dl=q[0]; dh=q[1]; sl=q[2]; sh=q[3];
}
#define dH_dd_ds_iv range_H
