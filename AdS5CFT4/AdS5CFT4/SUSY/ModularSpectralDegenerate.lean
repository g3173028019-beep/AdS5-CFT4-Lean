import AdS5CFT4.SUSY.ModularSpectralIsolation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Genuine coupling-space counterexample to removing the
branch-isolation premise. At the actual S fixed point, the
Cayley coordinate changes sign, hence two smooth model
eigenbranches may be exchanged with nonzero opposite slopes
while their unordered spectrum is dual invariant. This is a
counterexample to the inference from set-level duality alone,
not an assertion about a particular N=4 dimension. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Filter
open scoped Topology

def diskS(z:ℂ):ℂ:=(z-Complex.I)/(z+Complex.I)

theorem actual_disk_flip {z:ℂ}(H:0<z.im):
    diskS (mob 0 z)= -diskS z:=by
  have N:z≠0:=by intro E;rw [E,Complex.zero_im] at H;linarith
  have M:mob 0 z*z=(-1:ℂ):=by simp [mob,N,neg_mul]
  have A:(mob 0 z-Complex.I)*z= -Complex.I*(z-Complex.I):=by
    rw [sub_mul,M]
    linear_combination -Complex.I_sq
  have B:(mob 0 z+Complex.I)*z=Complex.I*(z+Complex.I):=by
    rw [add_mul,M]
    linear_combination -Complex.I_sq
  calc
    diskS (mob 0 z)=((mob 0 z-Complex.I)*z)/((mob 0 z+Complex.I)*z):=
      (mul_div_mul_right _ _ N).symm
    _= -Complex.I*(z-Complex.I)/(Complex.I*(z+Complex.I)):=by rw [A,B]
    _= -diskS z:=by rw [neg_mul,neg_div,mul_div_mul_left _ _ Complex.I_ne_zero,diskS]

lemma disk_center:diskS Complex.I=0:=by simp [diskS]

def high (E:ℝ)(z:ℂ):ℝ:=E+(diskS z).re
def low (E:ℝ)(z:ℂ):ℝ:=E-(diskS z).re

theorem actual_exchange (E:ℝ){z:ℂ}(H:0<z.im):
    high E (mob 0 z)=low E z ∧ low E (mob 0 z)=high E z :=by
  simp [high,low,actual_disk_flip H,sub_eq_add_neg]

lemma actual_degeneracy(E:ℝ):high E Complex.I=E ∧ low E Complex.I=E:=by
  simp [high,low,disk_center]

def radialPath(t:ℝ):ℂ:=(1+(t:ℂ))*Complex.I

lemma disk_path {t:ℝ}(H:t+2≠0): (diskS (radialPath t)).re=t/(t+2):=by
  have A:radialPath t-Complex.I=(t:ℂ)*Complex.I:=by unfold radialPath;ring
  have B:radialPath t+Complex.I=((t+2:ℝ):ℂ)*Complex.I:=by unfold radialPath;push_cast;ring
  rw [diskS,A,B,mul_div_mul_right _ _ Complex.I_ne_zero,←Complex.ofReal_div]
  exact Complex.ofReal_re _

theorem exchanged_nonzero_slopes (E:ℝ):
    HasDerivAt (fun t:ℝ=>high E (radialPath t)) (1/2) 0 ∧
    HasDerivAt (fun t:ℝ=>low E (radialPath t)) (-1/2) 0:=by
  have D:HasDerivAt (fun t:ℝ=>t/(t+2)) (1/2) 0:=by
    have Q:HasDerivAt (fun t:ℝ=>t+2) 1 0:=(hasDerivAt_id (0:ℝ)).add_const 2
    convert (hasDerivAt_id (0:ℝ)).div Q (by norm_num: (0:ℝ)+2≠0) using 1 <;>first | rfl | norm_num
  have Q0:ContinuousAt (fun t:ℝ=>t+2) 0:=continuousAt_id.add continuousAt_const
  have E0:∀ᶠ t:ℝ in 𝓝 0,t+2≠0:=Q0.eventually_ne (by norm_num)
  have F:HasDerivAt (fun t:ℝ=>(diskS (radialPath t)).re) (1/2) 0:=
    D.congr_of_eventuallyEq (E0.mono fun t ht=>disk_path ht)
  refine ⟨F.const_add E,?_⟩
  simpa [low,neg_div] using F.const_sub E

#print axioms actual_disk_flip
#print axioms actual_exchange
#print axioms exchanged_nonzero_slopes
end AdS5CFT4.SUSY.ModularSpectrum
