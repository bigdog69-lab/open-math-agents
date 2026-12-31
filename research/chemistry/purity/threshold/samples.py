"""Cross-check every polynomial region against the independent rational sums."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F

def main():
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    root = Path(__file__).resolve().parent
    source = run_path(str(root/'levels.py'))
    direct = run_path(str(root/'crosscheck.py'))['calc']
    checked = 0
    for h,e,s0,t0,xpos in source['regions']():
        z, w, den = source['region'](h,e,s0,t0,xpos)
        for i,j,l,p in [(0,0,0,0), (1,2,1,13), (7,2,2,31), (11,5,0,409),
                        (49,8,11,0), (20,25,6,1000000)]:
            large = s0 == h+e
            x = i if large else (1+i if xpos else 0)
            t = t0+j if s0+t0 == h+e else t0
            s = s0+l if large else s0
            d = 2*s+1-e
            y = x+d
            k = y+t
            a = 8*k*k+p
            A = s+t
            scale = F(1)
            if e:
                scale = (F(1,y-1)+F(s*(2*s-1),A)
                         + F(y*((s-1)*A+s*s), A*A*(A+1)))
            D = int(den(i,j,l,p))
            assert D > 0
            assert F(int(w(i,j,l,p)),D) == k**(2*h)*scale
            exact = direct(k,a,x,y,h+1)[1][h]
            assert F(int(z(i,j,l,p)),D) == exact
            checked += 1
        print('PASS',h,e,s0,t0,int(xpos),flush=True)
        del z,w,den
    assert checked == 480
    print('Matched',checked,'points to the separate level sums.')
if __name__=='__main__':
    main()
