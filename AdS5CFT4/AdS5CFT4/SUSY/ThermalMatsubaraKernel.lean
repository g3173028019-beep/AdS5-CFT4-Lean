import AdS5CFT4.SUSY.ThermalRetardedRead
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual bosonic Matsubara atomic integrals. At zero
frequency the equal-energy thermal transitions have a
nonzero Euclidean integral although their retarded
commutator weights vanish. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Complex Filter Set MeasureTheory
open scoped Topology

def matsuFreq(d:Data)(n:ℕ):ℝ:=2*Real.pi*n/d.beta

lemma matsuFreq_pos(d:Data){n:ℕ}(N:0<n):0<matsuFreq d n:=by
  unfold matsuFreq
  exact div_pos (by have := Real.pi_pos; positivity) d.beta_pos

lemma matsuFreq_period(d:Data)(n:ℕ):matsuFreq d n*d.beta=2*Real.pi*n:=by
  unfold matsuFreq
  field_simp [ne_of_gt d.beta_pos]

def matsuRate(d:Data)(p:Pair)(n:ℕ):ℂ:=
  Complex.I*(matsuFreq d n:ℂ)-(gap d p:ℂ)
def matsuKernel(d:Data)(p:Pair)(n:ℕ)(t:ℝ):ℂ:=
 (weight d p:ℂ)*Complex.exp (matsuRate d p n*(t:ℂ))

lemma matsuEndpoint(d:Data)(p:Pair)(n:ℕ):
    Complex.exp (matsuRate d p n*(d.beta:ℂ))=(Real.exp (-d.beta*gap d p):ℂ):=by
  have H:Complex.I*(matsuFreq d n:ℂ)*(d.beta:ℂ)=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
    have B:=congrArg (fun x:ℝ=>(x:ℂ)) (matsuFreq_period d n)
    push_cast at B
    calc _=Complex.I*((matsuFreq d n:ℂ)*(d.beta:ℂ)):=by ring
         _=_:=by rw [B];ring
  unfold matsuRate
  rw [sub_mul,H,sub_eq_add_neg,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma matsuKernel_continuous(d:Data)(p:Pair)(n:ℕ):Continuous (matsuKernel d p n):=by
  unfold matsuKernel
  fun_prop

lemma matsuKernel_read(d:Data)(p:Pair)(n:ℕ)(t:ℝ):
    matsuKernel d p n t=Complex.exp (Complex.I*(matsuFreq d n:ℂ)*(t:ℂ))*
      cell d p (-Complex.I*(t:ℂ)):=by
  unfold matsuKernel matsuRate cell phase
  rw [←mul_assoc,mul_comm (Complex.exp _ ) (weight d p:ℂ),mul_assoc,←Complex.exp_add]
  congr 2
  have H: -Complex.I*(-Complex.I*(t:ℂ))*(gap d p:ℂ)= -(gap d p:ℂ)*t:=by
    calc _=Complex.I^2*(t:ℂ)*(gap d p:ℂ):=by ring
      _=_:=by rw [Complex.I_sq];ring
  rw [H]
  ring

lemma matsuKernel_bound(d:Data)(p:Pair)(n:ℕ){t:ℝ}(T:t∈Icc 0 d.beta):
    ‖matsuKernel d p n t‖≤major d p:=by
  rw [matsuKernel_read d p n t,norm_mul,Complex.norm_exp]
  have H:(Complex.I*(matsuFreq d n:ℂ)*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [H,Real.exp_zero,one_mul]
  apply actual_cell_strip_bound
  simpa [closedStrip,Complex.mul_im] using And.intro T.2 T.1

theorem actual_matsu_nonzero_rate(d:Data)(p:Pair)(n:ℕ)(H:matsuRate d p n≠0):
    (∫t in (0:ℝ)..d.beta,matsuKernel d p n t)=
      -(signedWeight d p:ℂ)/matsuRate d p n:=by
  unfold matsuKernel
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex H,matsuEndpoint,
    ofReal_zero,mul_zero,Complex.exp_zero]
  unfold signedWeight
  rw [actual_weight_balance]
  push_cast
  ring

lemma matsu_rate_nonzero(d:Data)(p:Pair){n:ℕ}(N:0<n):matsuRate d p n≠0:=by
  intro H
  have J:=congrArg Complex.im H
  simp [matsuRate,Complex.mul_im] at J
  linarith [matsuFreq_pos d N]

theorem actual_matsu_atom(d:Data)(p:Pair){n:ℕ}(N:0<n):
    (∫t in (0:ℝ)..d.beta,matsuKernel d p n t)=
      -resolventCell d p (Complex.I*matsuFreq d n):=by
  rw [actual_matsu_nonzero_rate d p n (matsu_rate_nonzero d p N)]
  simp [resolventCell,matsuRate,neg_div]

theorem actual_matsu_zero_atom(d:Data)(p:Pair):
    (∫t in (0:ℝ)..d.beta,matsuKernel d p 0 t)=
      ((signedWeight d p/gap d p):ℂ)+if gap d p=0 then (d.beta*weight d p:ℝ) else 0:=by
  have H:matsuRate d p 0= -(gap d p:ℂ):=by simp [matsuRate,matsuFreq]
  by_cases J:gap d p=0
  · simp [matsuKernel,H,J,intervalIntegral.integral_const]
  · have K:matsuRate d p 0≠0:=by simpa [H] using J
    rw [actual_matsu_nonzero_rate d p 0 K,H,if_neg J]
    push_cast
    simp

#print axioms actual_matsu_atom
#print axioms actual_matsu_zero_atom
end AdS5CFT4.SUSY.ThermalLehmann
