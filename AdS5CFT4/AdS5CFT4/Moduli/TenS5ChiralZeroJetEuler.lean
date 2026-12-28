import AdS5CFT4.Moduli.TenS5ChiralStaticResidual
import AdS5CFT4.Moduli.TenS5ScalarBianchiEuler
import AdS5CFT4.Moduli.TenS5ChiralNonroundKinetic
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset Matrix ChiralTTGeometry
open ScalarBianchiEuler (Ext eta kinetic gaugeMatter potMat reducedRow rawBianchi actual_Bianchi_row all_angular_iff_trace)
open scoped Matrix BigOperators
abbrev D6:=Matrix Axis Axis ℝ
def accDP(t s:Vec)(μ:Ext):D6:=if μ=1 then diagonal (fun i=>2*t i*s i) else 0
lemma actual_inverse_acc(t s:Vec)(ht:∀i,0<t i):
 (diagonal t:D6)⁻¹*diagonal (fun i=>2*t i*s i)=(2:ℝ)•diagonal s:=by
 rw [ChiralNonroundKinetic.actual_diag_inv t ht,diagonal_mul_diagonal]
 ext i j;by_cases h:i=j
 · subst j;simp [Matrix.diagonal,Matrix.smul_apply,smul_eq_mul];field_simp [(ht i).ne'] <;>ring
 · simp [Matrix.diagonal,Matrix.smul_apply,h]
lemma actual_acc_kinetic(t s:Vec)(ht:∀i,0<t i):
 kinetic (diagonal t:D6) (fun _=>0) (accDP t s)=(2:ℝ)•diagonal s:=by
 unfold kinetic
 simp only [mul_zero,zero_mul,sub_zero]
 rw [sum_eq_single (1:Ext)]
 · simp [accDP,eta,actual_inverse_acc t s ht]
 · intro μ _ hμ;simp [accDP,hμ]
 · simp
lemma actual_diagonal_pot(t:Vec):potMat (diagonal t:D6)=diagonal (W t):=by
 unfold potMat;rw [diagonal_mul_diagonal,Matrix.trace_diagonal]
 ext i j;by_cases h:i=j
 · subst j;simp [Matrix.diagonal,Matrix.smul_apply,smul_eq_mul,W,tr];ring
 · simp [Matrix.diagonal,Matrix.smul_apply,h]
/-- True original scalar matrix Bianchi at L=1, no gauge or DT,
selected spacelike second jet T''=2T S. The row is not declared
zero but scalar I when pulled back to every tangent direction. -/
theorem actual_acc_row(t s:Vec)(ht:∀i,0<t i):
 reducedRow 1 (diagonal t:D6) (fun _=>0) (accDP t s) (fun _ _=>0)=(2:ℝ)•diagonal s-(2:ℝ)•diagonal (W t):=by
 unfold reducedRow;rw [actual_acc_kinetic t s ht,actual_diagonal_pot]
 simp [gaugeMatter,ScalarBianchiEuler.gaugeWeight]
theorem actual_acc_onShell(t s:Vec)(ht:∀i,0<t i)(hs:∑i:Axis,s i=0)
 (H:∃c:ℝ,reducedRow 1 (diagonal t:D6) (fun _=>0) (accDP t s) (fun _ _=>0)=c•1):
 ∀i,s i=W t i-(∑j:Axis,W t j)/6:=by
 rcases H with ⟨c,H⟩;rw [actual_acc_row t s ht] at H
 have E(i:Axis):2*s i-2*W t i=c:=by
   have P:=congrArg (fun M:D6=>M i i) H
   simpa [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] using P
 have C:2*(∑i:Axis,s i)-2*(∑i:Axis,W t i)=6*c:=by
   have Z: (∑i:Axis,(2*s i-2*W t i))=(∑_:Axis,c):=sum_congr rfl (fun i _=>E i)
   simpa [sum_sub_distrib,←mul_sum] using Z
 rw [hs] at C;intro i;linarith [E i]
/-- Original electric F5 Bianchi vanishes for every round sphere point
and tangent test (geometric exterior decomposition input as in
ScalarBianchiEuler). Actual result identifies forced acceleration. -/
theorem actual_all_angle_acc(t s:Vec)(ht:∀i,0<t i)(hs:∑i:Axis,s i=0)
 (H:∀y w:Vec, y ⬝ᵥ y = 1 → y ⬝ᵥ w = 0 → rawBianchi 1 (diagonal t:D6) (fun _=>0) (accDP t s) (fun _ _=>0) y w=0):
 ∀i,s i=W t i-(∑j:Axis,W t j)/6:=by
 apply actual_acc_onShell t s ht hs
 apply (all_angular_iff_trace _).mp
 intro y w hy hw
 rw [←actual_Bianchi_row 1 (diagonal t:D6) (by simp) (fun _=>0) (accDP t s) (fun _ _=>0) (by simp) y w]
 exact H y w hy hw
#print axioms actual_inverse_acc
#print axioms actual_acc_kinetic
#print axioms actual_acc_row
#print axioms actual_acc_onShell
#print axioms actual_all_angle_acc
end AdS5CFT4.Moduli.ChiralStaticAmbient
