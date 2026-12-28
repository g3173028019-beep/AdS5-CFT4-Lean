import AdS5CFT4.SUSY.SpinningMarginalSphereReduction
/-! Arbitrary complex null polarizations of actual four-dimensional
symmetric-traceless primaries. Their true round S³ pairing follows
from the measured six-dimensional null harmonic and the separately
verified Gaussian dimension reduction. No formal trace-pairing measure. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators Complex
open AdS5CFT4.Protected
abbrev Four:=Fin 4→ℂ
def dot(z w:Four):ℂ:=∑i,z i*w i
def real4(x:T):Four:=![(x 0).re,(x 0).im,(x 1).re,(x 1).im]
def pol(z:Four)(x:T):ℂ:=dot z (real4 x)
def embed(z:Four):RoundFive.Six:=![0,0,z 0,z 1,z 2,z 3]

lemma actual_embedded_dot(z w:Four):RoundFive.scalar (embed z) (embed w)=dot z w:=by
  simp [RoundFive.scalar,embed,dot,Fin.sum_univ_succ]

lemma actual_embedded_wave(z:Four)(s:S5):
    RoundFive.harmonic (embed z) s=pol z (rest s.val):=by
  simp [RoundFive.harmonic,RoundFive.scalar,RoundFive.real6,embed,pol,dot,real4,rest,
    coords,Fin.sum_univ_succ]

lemma pol_hom(z:Four)(r:ℝ)(x:T):pol z (r • x)=(r:ℂ)*pol z x:=by
  unfold pol dot real4
  simp [PiLp.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im,Fin.sum_univ_succ] <;> ring

theorem actual_equal_null_pair(z w:Four)(hz:dot z z=0)(hw:dot w w=0)(k:ℕ):
    (∫s:S,pol z s.val^k*pol w s.val^k ∂angular)=
      (2*(Real.pi:ℂ)^2/((2:ℂ)^k*(k+1)))*(dot z w)^k:=by
  have hZ:RoundFive.scalar (embed z) (embed z)=0:=by rwa [actual_embedded_dot]
  have hW:RoundFive.scalar (embed w) (embed w)=0:=by rwa [actual_embedded_dot]
  have E:=RoundFive.two_null (embed z) (embed w) hZ hW k
  simp_rw [actual_embedded_wave,actual_embedded_dot] at E
  let F:=fun x:T=>pol z x^k*pol w x^k
  have H:=angular_reduce k F (fun r hr x=>by
    unfold F
    rw [pol_hom,pol_hom,mul_pow,mul_pow,show 2*k=k+k by omega,pow_add];ring)
  change (∫s:S,F s.val ∂angular)=_ 
  rw [H]
  change (k+2:ℂ)/(Real.pi:ℂ)*(∫s:S5,pol z (rest s.val)^k*pol w (rest s.val)^k ∂RoundFive.angular)=_
  rw [E]
  unfold RoundFive.sphereTwo
  push_cast
  have hp:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have h1:(k+1:ℂ)≠0:=by exact_mod_cast (show k+1≠0 by omega)
  have h2:(k+2:ℂ)≠0:=by exact_mod_cast (show k+2≠0 by omega)
  have h3:(2:ℂ)^k≠0:=pow_ne_zero _ (by norm_num)
  field_simp [hp,h1,h2,h3] <;>ring

theorem actual_volume:(∫s:S,(1:ℂ) ∂angular)=2*(Real.pi:ℂ)^2:=by
  have E:=actual_equal_null_pair (0:Four) 0 (by simp [dot]) (by simp [dot]) 0
  simpa using E

def mean(F:S→ℂ):ℂ:=(2*(Real.pi:ℂ)^2)⁻¹*∫s:S,F s ∂angular

theorem literal_normalized_pair(z w:Four)(hz:dot z z=0)(hw:dot w w=0)(k:ℕ):
    mean (fun s=>pol z s.val^k*pol w s.val^k)=(dot z w)^k/((2:ℂ)^k*(k+1)):=by
  unfold mean
  rw [actual_equal_null_pair z w hz hw k]
  have hp:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] <;>ring

#print axioms actual_equal_null_pair
#print axioms actual_volume
#print axioms literal_normalized_pair
end AdS5CFT4.SUSY.SpinningMarginal
