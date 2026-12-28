import AdS5CFT4.Perturbative.CircularSUFrame
import AdS5CFT4.Perturbative.BMNPlaneWave
import AdS5CFT4.Perturbative.MagnonCentralCharacter
import Mathlib.GroupTheory.Perm.Fin
/-! # Reconstructed physical one-loop SU(1|1) two-fermion spectral packet.
Input: the planar graded-permutation link of the closed boson/fermion
singleton subsector, with the same λ/(8π²) normalization. On the ordered
antisymmetric two-occupation representation the graded link is literally a
transposition of positions (in particular it is minus one if both
occupied). Derive the full cyclic spectral action; do not replace the
adjacent contact by a bosonic ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBMN
open Complex Matrix Finset MagnonRep Real Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
variable {α:Type*} [Fintype α] [DecidableEq α]
def slater (u v:α→ℂ) (i j:α):ℂ:=u i*v j-v i*u j
def bond (a b:α) (u:α→ℂ):α→ℂ:=fun i=>u i-u (Equiv.swap a b i)
def pairBond (a b:α) (f:α→α→ℂ):α→α→ℂ:=fun i j=>f i j-f (Equiv.swap a b i) (Equiv.swap a b j)
theorem anti (u v:α→ℂ) (i j:α):slater u v i j= -slater u v j i:=by unfold slater;ring
theorem contact (u v:α→ℂ) (a b:α):pairBond a b (slater u v) a b=2*slater u v a b:=by unfold pairBond;rw [Equiv.swap_apply_left,Equiv.swap_apply_right,anti u v b a];ring
theorem no_double (u v:α→ℂ) (a b i j:α):slater (bond a b u) (bond a b v) i j=0:=by
  unfold slater bond
  by_cases A:i=a <;>by_cases B:i=b <;>by_cases C:j=a <;>by_cases D:j=b <;>
    simp [A,B,C,D,Equiv.swap_apply_of_ne_of_ne,Equiv.swap_apply_left,Equiv.swap_apply_right] <;>ring
theorem exact_two_link (u v:α→ℂ) (a b i j:α):
    pairBond a b (slater u v) i j=slater (bond a b u) v i j+slater u (bond a b v) i j:=by
  have H:=no_double u v a b i j
  unfold slater bond at H
  unfold pairBond slater bond;linear_combination -H
def H1 (τ:Equiv.Perm α) (u:α→ℂ):α→ℂ:=fun i=>∑a:α,bond a (τ a) u i
def H2 (τ:Equiv.Perm α) (f:α→α→ℂ):α→α→ℂ:=fun i j=>∑a:α,pairBond a (τ a) f i j
theorem measured_two (τ:Equiv.Perm α) (u v:α→ℂ) (i j:α):
    H2 τ (slater u v) i j=slater (H1 τ u) v i j+slater u (H1 τ v) i j:=by
  unfold H2;rw [show (fun a:α=>pairBond a (τ a) (slater u v) i j)=(fun a=>slater (bond a (τ a) u) v i j+slater u (bond a (τ a) v) i j) from funext (fun a=>exact_two_link u v a (τ a) i j)]
  simp only [slater,H1,sum_add_distrib,sum_sub_distrib,sum_mul,mul_sum]
theorem one_laplacian (τ:Equiv.Perm α) (D:∀i,τ i≠i) (f:α→ℂ) (i:α):
    H1 τ f i=2*f i-f (τ i)-f (τ.symm i):=by
  have E (a:α):bond a (τ a) f i=
      (if a=i then f i-f (τ i) else 0)+(if τ a=i then f i-f (τ.symm i) else 0):=by
    by_cases A:a=i
    · subst a;simp [bond,D]
    · by_cases B:τ a=i
      · have C:τ.symm i=a:=by rw [←B];simp
        simp [bond,A,B,C]
      · have C:i≠a:=Ne.symm A;have J:i≠τ a:=Ne.symm B
        simp [bond,A,B,Equiv.swap_apply_of_ne_of_ne,C,J]
  unfold H1;simp_rw [E];rw [Finset.sum_add_distrib]
  have W:(∑a:α,if τ a=i then f i-f (τ.symm i) else 0)=f i-f (τ.symm i):=by
    rw [Finset.sum_eq_single (τ.symm i)];simp
    · intro b _ B;have N:τ b≠i:=by intro C;apply B;apply τ.injective;simpa using C
      simp [N]
    · simp
  rw [W];simp;ring
def mode (p:ℝ) {L:ℕ} (i:Fin L):ℂ:=phase (p*i.val)
def pval (L:ℕ) (m:ℤ):ℝ:=2*π*m/L
def energy (p:ℝ):ℂ:=2-phase p-phase (-p)
theorem mode_step {L:ℕ} (N:0<L) (m:ℤ) (i:Fin L):
    mode (pval L m) (finRotate L i)=phase (pval L m)*mode (pval L m) i:=by
  cases L with
  | zero=>omega
  | succ n=>
    have W:phase (pval (n+1) m*(n+1:ℕ))=1:=by
      have E:pval (n+1) m*(n+1:ℕ)=(m:ℝ)*(2*π):=by
        unfold pval;push_cast;field_simp [show ((n:ℝ)+1)≠0 by positivity] <;>ring
      rw [E];simpa [phase,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m
    unfold mode
    rw [←phase_add,coe_finRotate]
    by_cases E:i=Fin.last n
    · simp [E]
      simpa [phase,add_mul,mul_add,mul_comm (pval (n+1) m),add_comm] using W.symm
    · simp [E];congr 1;push_cast;ring
theorem backward_step {L:ℕ} (N:0<L) (m:ℤ) (i:Fin L):
    mode (pval L m) ((finRotate L).symm i)=phase (-pval L m)*mode (pval L m) i:=by
  have E:=mode_step N m ((finRotate L).symm i)
  rw [Equiv.apply_symm_apply] at E
  rw [E,←mul_assoc,CircularCurve.phase_inv,one_mul]
theorem pneg (L:ℕ) (m:ℤ):pval L (-m)= -pval L m:=by unfold pval;push_cast;ring
theorem rotate_no_fixed {L:ℕ} (N:2≤L) (i:Fin L):finRotate L i≠i:=by
  cases L with
  | zero=>omega
  | succ n=>
    intro E;have C:=congrArg Fin.val E;rw [coe_finRotate] at C;split at C
    · rename_i p;simp [p] at C;omega
    · omega
theorem one_energy {L:ℕ} (N:2≤L) (m:ℤ):
    H1 (finRotate L) (mode (pval L m))=energy (pval L m) • mode (pval L m):=by
  funext i
  rw [one_laplacian _ (rotate_no_fixed N),mode_step (by omega) m,backward_step (by omega) m]
  simp [energy];ring
theorem actual_pair {L:ℕ} (N:2≤L) (m:ℤ):
    H2 (finRotate L) (slater (mode (pval L m)) (mode (pval L (-m))))=
      fun i j=>2*energy (pval L m)*slater (mode (pval L m)) (mode (pval L (-m))) i j:=by
  funext i j;rw [measured_two,one_energy N m,one_energy N (-m)]
  have E:energy (pval L (-m))=energy (pval L m):=by rw [pneg];unfold energy;ring
  rw [E];unfold slater; simp only [Pi.smul_apply,smul_eq_mul];ring
theorem scalar_energy (p:ℝ):2*energy p=(8*Real.sin (p/2)^2:ℝ):=by
  unfold energy phase;simp only [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  have D:Real.cos p=1-2*Real.sin (p/2)^2:=by rw [←Real.cos_two_mul_eq_one_sub];congr 1;ring
  rw [D];push_cast;ring
theorem fermionic_pair_BMN (m:ℕ):
    Tendsto (fun J:ℕ=>((J:ℝ)^2/(8*π^2))*(2*energy (pval (J+1) m)).re) atTop
      (𝓝 (deriv (BMN.stringPair m) 0)):=by
  have A:=BMN.oneLoop_ppWave_match m
  apply A.congr
  intro J;rw [scalar_energy,Complex.ofReal_re,BMN.gaugeCoefficient]
  have E:pval (J+1) (m:ℤ)/2=BMN.angle J m:=by
    unfold pval BMN.angle;push_cast;ring
  rw [E]
end AdS5CFT4.Perturbative.FermionBMN
#print axioms AdS5CFT4.Perturbative.FermionBMN.actual_pair
#print axioms AdS5CFT4.Perturbative.FermionBMN.fermionic_pair_BMN
