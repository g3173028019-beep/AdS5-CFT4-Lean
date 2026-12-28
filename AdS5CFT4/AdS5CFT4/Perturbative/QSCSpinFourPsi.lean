import AdS5CFT4.Perturbative.QSCSpinFourRoots
import Mathlib.Analysis.PSeries
/-! # The actual QSC convergent inverse Ψ for the selected polynomial
Marboe--Volin (5),(56): Ψ f(u)=Σ f(u+i n) when convergent.
Here the physical L=2, S=4 Baxter polynomial gives the precise
kernel 1/[u²Q^-Q^+]. Its upper-half-plane absolute convergence is
proved directly from the actual four real roots. The difference
identity is a genuine telescoping of a convergent infinite sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex Real Filter
open scoped Topology

def minusQ(u:ℂ):ℂ:=Q4 (u-I/2)
def plusQ(u:ℂ):ℂ:=Q4 (u+I/2)
def psiKernel(u:ℂ):ℂ:=1/(u^2*minusQ u*plusQ u)
def psiTerm(u:ℂ)(n:ℕ):ℂ:=psiKernel (u+(n:ℂ)*I)
def psi(u:ℂ):ℂ:=∑'n,psiTerm u n

theorem upper_nonzero {u:ℂ}(U:1≤u.im):u≠0∧minusQ u≠0∧plusQ u≠0:=by
  have A:u≠0:=by intro h;rw [h,zero_im] at U;norm_num at U
  have B:(u-I/2).im≠0:=by
    have E:(u-I/2).im=u.im-1/2:=by norm_num [Complex.sub_im,Complex.div_im]
    rw [E];linarith
  have C:(u+I/2).im≠0:=by
    have E:(u+I/2).im=u.im+1/2:=by norm_num [Complex.add_im,Complex.div_im]
    rw [E];linarith
  exact ⟨A,Q4_nonzero_of_im B,Q4_nonzero_of_im C⟩

theorem psiTerm_majorant {u:ℂ}(U:1≤u.im)(n:ℕ):
    ‖psiTerm u n‖≤256/((n:ℝ)+1)^10:=by
  let z:=u+(n:ℂ)*I
  let k:ℝ:=(n:ℝ)+1
  have K:0<k:=by unfold k;positivity
  have J:k≤z.im:=by simp [z,k,Complex.add_im,Complex.mul_im];linarith
  have J1:k/2≤(z-I/2).im:=by
    have E:(z-I/2).im=z.im-1/2:=by norm_num [Complex.sub_im,Complex.div_im]
    rw [E];unfold k at *;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have J2:k/2≤(z+I/2).im:=by
    have E:(z+I/2).im=z.im+1/2:=by norm_num [Complex.add_im,Complex.div_im]
    rw [E];linarith
  have N:k≤‖z‖:=J.trans (by rw [←abs_of_nonneg (K.le.trans J)];exact Complex.abs_im_le_norm _)
  have M:(k/2)^4≤‖minusQ z‖:=
    (pow_le_pow_left₀ (by positivity : 0≤k/2) J1 _).trans (Q4_norm_lower ((by positivity : 0≤k/2).trans J1))
  have P:(k/2)^4≤‖plusQ z‖:=
    (pow_le_pow_left₀ (by positivity : 0≤k/2) J2 _).trans (Q4_norm_lower ((by positivity : 0≤k/2).trans J2))
  have C:0<k^2*(k/2)^4*(k/2)^4:=by positivity
  have E:k^2*(k/2)^4*(k/2)^4≤‖z‖^2*‖minusQ z‖*‖plusQ z‖:=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ K.le N _) M (by positivity) (by positivity))
      P (by positivity) (by positivity)
  change ‖psiKernel z‖≤256/k^10
  unfold psiKernel
  rw [one_div,norm_inv,norm_mul,norm_mul,norm_pow,←one_div]
  have L:=one_div_le_one_div_of_le C E
  apply L.trans
  field_simp [K.ne'] <;>ring_nf <;>norm_num

theorem psi_summable {u:ℂ}(U:1≤u.im):Summable (psiTerm u):=by
  have S:Summable (fun n:ℕ=>1/(n:ℝ)^10):=Real.summable_one_div_nat_pow.mpr (by decide)
  have T:Summable (fun n:ℕ=>256/((n:ℝ)+1)^10):=by
    have R:=((summable_nat_add_iff 1).2 S).mul_left (256:ℝ)
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using R
  exact (T.of_nonneg_of_le (fun n=>norm_nonneg _) (psiTerm_majorant U)).of_norm

theorem psi_shift {u:ℂ}(U:1≤u.im):psi u-psi (u+I)=psiKernel u:=by
  have E:∀n:ℕ,psiTerm u (n+1)=psiTerm (u+I) n:=by
    intro n
    unfold psiTerm
    congr 1
    push_cast
    ring
  have T:psi u=psiKernel u+∑'n,psiTerm u (n+1):=by
    unfold psi
    have H:psiTerm u 0=psiKernel u:=by simp [psiTerm]
    simpa only [H] using (psi_summable U).tsum_eq_zero_add
  rw [show (∑'n,psiTerm u (n+1))=psi (u+I) by unfold psi;simp_rw [E]] at T
  rw [T]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.psi_summable
#print axioms AdS5CFT4.Perturbative.QSC.psi_shift
