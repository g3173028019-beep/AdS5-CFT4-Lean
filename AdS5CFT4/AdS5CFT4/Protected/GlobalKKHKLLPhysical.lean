import AdS5CFT4.Protected.GlobalKKHKLLFourier
import AdS5CFT4.Protected.GlobalCylinderEndpoint
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real Set Filter MeasureTheory Polynomial
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi)
open scoped Interval Topology

def boundaryAmp(k n:ℕ):ℝ:=(poly (4+(k:ℝ)) 0 n).eval 1
lemma Gnat(m:ℕ):Gamma ((m:ℝ)+1)=(m.factorial:ℝ):=by simpa using Gamma_nat_eq_factorial m
theorem actual_boundaryAmp(k n:ℕ):boundaryAmp k n=ampFormula k n:=by
 unfold boundaryAmp ampFormula
 rw [AdS5CFT4.Protected.GlobalCylinder.endpoint_formula (by linarith [show 0≤(k:ℝ) by positivity]:2≤4+(k:ℝ))]
 simp only [Nat.cast_zero,add_zero,zero_add]
 have G2:Gamma 2=1:=by simpa using Gnat 1
 rw [show (n:ℝ)+(4+(k:ℝ))-1=((n+k+2:ℕ):ℝ)+1 by push_cast;ring,
  show 4+(k:ℝ)-1=((k+2:ℕ):ℝ)+1 by push_cast;ring,
  show (n:ℝ)+2=((n+1:ℕ):ℝ)+1 by push_cast;ring,G2]
 simp only [Gnat,mul_one]
lemma center_value(k n:ℕ):mode (4+(k:ℝ)) 0 n 0=1:=by
 simp [mode,AdS4CFT3.GlobalSpectrum.prefactor,←Polynomial.coeff_zero_eq_eval_zero,normalized_mode]
lemma freq_read(k n:ℕ):omega (4+(k:ℝ)) 0 n=freq k n:=by unfold omega freq;push_cast;ring
theorem actual_KK_wave{L x:ℝ}(hL:0<L)(hx:0<x)(hx1:x<1)(k n:ℕ):
 separatedKG L (4+(k:ℝ)) (freq k n) 0 (mode (4+(k:ℝ)) 0 n) x=0:=by
 rw [←freq_read];exact physical_normal_modes hL hx hx1 _ _ _
def phase(k n:ℕ)(a b t:ℝ):ℝ:=a*cos (freq k n*t)+b*sin (freq k n*t)
def boundary(k n:ℕ)(a b t:ℝ):ℝ:=boundaryAmp k n*phase k n a b t
def bulk(k n:ℕ)(a b t x:ℝ):ℝ:=mode (4+(k:ℝ)) 0 n x*phase k n a b t
theorem actual_UV(k n:ℕ)(a b t:ℝ):Tendsto (fun x=>bulk k n a b t x/(1-x)^((4+(k:ℝ))/2)) (𝓝[<]1) (𝓝 (boundary k n a b t)):=by
 have C:=(regular_UV (4+(k:ℝ)) 0 n).mul_const (phase k n a b t)
 apply C.congr';filter_upwards with x
 unfold bulk;ring
def weightedSin(k:ℕ)(w t:ℝ):ℝ:=log (cos t)*(cos t^k*sin (w*t))
lemma sin_int(k:ℕ)(w:ℝ):IntervalIntegrable (weightedSin k w) volume lo hi:=by
 unfold weightedSin
 have C:Continuous (fun t:ℝ=>cos t^k*sin (w*t)):=by fun_prop
 exact intervalIntegrable_log_cos.mul_continuousOn C.continuousOn
lemma odd_weighted_sine(k:ℕ)(w:ℝ):(∫u in lo..hi,weightedSin k w u)=0:=by
 let f:=weightedSin k w
 have E:=intervalIntegral.integral_comp_neg (f:=f) (a:=lo) (b:=hi)
 have A:-hi=lo:=by unfold hi lo;ring
 have B:-lo=hi:=by unfold hi lo;ring
 rw [A,B] at E
 have O:(fun u=>f (-u))=fun u=>-f u:=by
  funext u;unfold f weightedSin;rw [cos_neg,mul_neg,sin_neg];ring
 rw [O,intervalIntegral.integral_neg] at E
 change -(∫u in lo..hi,weightedSin k w u)=_ at E
 linarith

def smear(k:ℕ)(g:ℝ→ℝ)(t:ℝ):ℝ:=kernelScale k*(∫u in lo..hi,log (cos u)*(cos u^k*g (t+u)))
def quadrature(k n:ℕ)(a b t:ℝ):ℝ:=b*cos (freq k n*t)-a*sin (freq k n*t)
theorem actual_smear_mode(k n:ℕ)(a b t:ℝ):smear k (boundary k n a b) t=bulk k n a b t 0:=by
 have E:(fun u=>log (cos u)*(cos u^k*boundary k n a b (t+u)))=
    fun u=>(boundaryAmp k n*phase k n a b t)*weighted k (freq k n) u+
     (boundaryAmp k n*quadrature k n a b t)*weightedSin k (freq k n) u:=by
  funext u;unfold boundary phase quadrature weighted weightedSin
  rw [show freq k n*(t+u)=freq k n*t+freq k n*u by ring,cos_add,sin_add];ring
 unfold smear bulk
 rw [E,intervalIntegral.integral_add ((weighted_int k _).const_mul _) ((sin_int k _).const_mul _),
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,odd_weighted_sine,mul_zero,add_zero,
   ←row,actual_boundaryAmp,center_value,one_mul]
 calc
  _=(kernelScale k*ampFormula k n*row k n)*phase k n a b t:=by ring
  _=_:=by rw [true_amplitude_product,one_mul]
#print axioms actual_boundaryAmp
#print axioms actual_KK_wave
#print axioms actual_UV
#print axioms actual_smear_mode
end AdS5CFT4.Protected.GlobalKKHKLL
