import AdS5CFT4.Protected.HiddenTenTwistEightLoopExponent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Perform the actual complex logarithmic branches on all
three mixed tree-shifted primary powers. The finite spectral
sum can contain signed mixed overlap weights. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightLoop
open Real Filter Finset
open scoped Topology
def branch(b:ℤ)(L E e:ℝ):ℂ:=
 Complex.exp (((e*E:ℝ):ℂ)*((L:ℂ)+(b:ℂ)*(2*π)*Complex.I))
def disco(L E e:ℝ):ℝ:=(branch 0 L E e-(branch 1 L E e+branch (-1) L E e)/2).re
def mixedDisco(p q:Fin 3)(L e:ℝ):ℝ:=∑a,weight p q a*disco L (energies a) e

theorem actual_branch(b:ℤ)(L E e:ℝ):
 (branch b L E e).re=exp (e*E*L)*cos (b*(2*π*e*E)):=by
 have T:((e*E:ℝ):ℂ)*((L:ℂ)+(b:ℂ)*(2*π)*Complex.I)=
       ((e*E*L:ℝ):ℂ)+((b*(2*π*e*E):ℝ):ℂ)*Complex.I:=by push_cast;ring
 unfold branch;rw [T,Complex.exp_re]
 simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem actual_disco(L E e:ℝ):disco L E e=exp (e*E*L)*(1-cos (2*π*e*E)):=by
 unfold disco
 rw [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,actual_branch,actual_branch,actual_branch]
 push_cast;simp [cos_neg];ring

lemma chord(x:ℝ):1-cos (2*x)=2*x^2*(sinc x)^2:=by
 by_cases h:x=0
 · simp [h]
 · rw [cos_two_mul_eq_one_sub,sinc_of_ne_zero h]
   field_simp [h]
   ring

def normalizedMode(L E e:ℝ):ℝ:=2*π^2*E^2*exp (e*E*L)*(sinc (π*e*E))^2
lemma real_factor(L E e:ℝ):disco L E e=e^2*normalizedMode L E e:=by
 rw [actual_disco,show 2*π*e*E=2*(π*e*E) by ring,chord]
 unfold normalizedMode;ring

theorem actual_mixed_dDisc(p q:Fin 3)(L:ℝ):
 Tendsto (fun e=>mixedDisco p q L e/e^2) (𝓝[≠] 0) (𝓝 (4*π^2*cut p q)):=by
 let F(e:ℝ):ℝ:=∑a,weight p q a*normalizedMode L (energies a) e
 have H:Continuous F:=by unfold F normalizedMode;fun_prop
 have Z:F 0=4*π^2*cut p q:=by
   unfold F normalizedMode
   simp only [zero_mul,mul_zero,exp_zero,sinc_zero,mul_one,one_pow]
   rw [←independently_loop p q,mul_sum]
   apply sum_congr rfl;intro a _;ring
 have T:Tendsto F (𝓝[≠] 0) (𝓝 (4*π^2*cut p q)):=by
   rw [←Z];exact H.continuousAt.continuousWithinAt
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with e he
 have hn:e≠0:=he
 unfold F mixedDisco
 simp_rw [real_factor]
 rw [←show (e^2*(∑a,weight p q a*normalizedMode L (energies a) e))=
     (∑a,weight p q a*(e^2*normalizedMode L (energies a) e)) by
     rw [mul_sum];apply sum_congr rfl;intro a _;ring]
 field_simp [hn]

#print axioms actual_branch
#print axioms actual_mixed_dDisc
end AdS5CFT4.Protected.HiddenTen.EightLoop
