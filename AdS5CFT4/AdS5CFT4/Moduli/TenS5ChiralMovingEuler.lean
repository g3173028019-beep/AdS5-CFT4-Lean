import AdS5CFT4.Moduli.TenS5ChiralMovingCoframe
import AdS5CFT4.Moduli.TenS5ChiralZeroJetMass
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Matrix Finset ChiralTTGeometry
open ChiralMoving (flowT flowD flowVel actual_Tjet actual_Tsecond actual_D0)
open ScalarBianchiEuler (Ext eta kinetic gaugeMatter potMat reducedRow rawBianchi actual_Bianchi_row all_angular_iff_trace)
open scoped Matrix BigOperators
/-- Actual first/second diagonal scalar entries along Gaussian radial
x. h=J'/J gives covariant 5d derivative contraction at chosen event. -/
lemma actual_moving_entries(d s p:Vec)(h:ℝ)(i:Axis):
 deriv (fun x=>flowT d s p x i) 0=2*(d i)^2*s i ∧
 deriv (fun t=>deriv (fun x=>flowT d s p x i) t) 0+h*deriv (fun x=>flowT d s p x i) 0=2*(d i)^2*((p+h•s) i)+4*(d i)^2*(s i)^2:=by
 unfold flowT;constructor
 · rw [(actual_Tjet d s p 0 i).deriv];simp [actual_D0,flowVel] <;>ring
 · rw [actual_Tsecond d s p i,(actual_Tjet d s p 0 i).deriv];simp [actual_D0,flowVel,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def movingP(t s:Vec)(μ:Ext):D6:=if μ=1 then diagonal (fun i=>2*t i*s i) else 0
def movingDP(t s p:Vec)(μ:Ext):D6:=if μ=1 then diagonal (fun i=>2*t i*p i+4*t i*(s i)^2) else 0
lemma actual_moving_contraction(t s p:Vec)(tp:∀i,0<t i):
 (diagonal t:D6)⁻¹*diagonal (fun i=>2*t i*p i+4*t i*(s i)^2)-
 (diagonal t:D6)⁻¹*diagonal (fun i=>2*t i*s i)*(diagonal t:D6)⁻¹*diagonal (fun i=>2*t i*s i)=(2:ℝ)•diagonal p:=by
 rw [ChiralNonroundKinetic.actual_diag_inv t tp];simp only [diagonal_mul_diagonal]
 ext i j;by_cases h:i=j
 · subst j;simp [Matrix.diagonal,Matrix.smul_apply,smul_eq_mul];field_simp [(tp i).ne'] <;>ring
 · simp [Matrix.diagonal,Matrix.smul_apply,h]
theorem actual_moving_kinetic(t s p:Vec)(tp:∀i,0<t i):
 kinetic (diagonal t:D6) (movingP t s) (movingDP t s p)=(2:ℝ)•diagonal p:=by
 unfold kinetic;rw [sum_eq_single (1:Ext)]
 · simp only [movingP,movingDP,if_pos rfl,if_true];rw [actual_moving_contraction t s p tp];norm_num [eta]
 · intro μ _ hμ;simp [movingP,movingDP,hμ]
 · simp
/-- Original dF5 scalar Bianchi row at nonzero DT. The effective
relative acceleration is p (i.e. p_eff=p_bare+h s). All 4 s²
pieces cancel from the true covariant derivative T⁻¹ DT. -/
lemma actual_moving_row(t s p:Vec)(tp:∀i,0<t i):
 reducedRow 1 (diagonal t:D6) (movingP t s) (movingDP t s p) (fun _ _=>0)=reducedRow 1 (diagonal t:D6) (fun _=>0) (accDP t p) (fun _ _=>0):=by
 unfold reducedRow;rw [actual_moving_kinetic t s p tp,actual_acc_kinetic t p tp]
lemma actual_eff_trace(s p:Vec)(h:ℝ)(hs:∑i:Axis,s i=0)(hp:∑i:Axis,p i=0):∑i:Axis,(p+h•s) i=0:=by
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,hp,hs,mul_zero,add_zero]
theorem actual_moving_onShell(t s p:Vec)(h:ℝ)(tp:∀i,0<t i)(hs:∑i:Axis,s i=0)(hp:∑i:Axis,p i=0)
 (row:∃c:ℝ,reducedRow 1 (diagonal t:D6) (movingP t s) (movingDP t s (p+h•s)) (fun _ _=>0)=c•1):
 ∀i,(p+h•s) i=W t i-drift t:=by
 rw [actual_moving_row t s (p+h•s) tp] at row
 exact actual_acc_onShell t (p+h•s) tp (actual_eff_trace s p h hs hp) row
/-- True all-angle original raw scalar Bianchi gives precisely row
condition used downstream, not additional selected stationarity. -/
theorem actual_moving_angular_onShell(t s p:Vec)(h:ℝ)(tp:∀i,0<t i)(hs:∑i:Axis,s i=0)(hp:∑i:Axis,p i=0)
 (H : ∀ y w : Vec, y⬝ᵥy=1 → y⬝ᵥw=0 → rawBianchi 1 (diagonal t:D6) (movingP t s) (movingDP t s (p+h•s)) (fun _ _=>0) y w=0):
 ∀i,(p+h•s) i=W t i-drift t:=by
 apply actual_moving_onShell t s p h tp hs hp
 apply (all_angular_iff_trace _).mp;intro y w hy hw
 rw [←actual_Bianchi_row 1 (diagonal t:D6) (by simp) (movingP t s) (movingDP t s (p+h•s)) (fun _ _=>0) (by simp) y w]
 exact H y w hy hw
#print axioms actual_moving_entries
#print axioms actual_moving_kinetic
#print axioms actual_moving_row
#print axioms actual_moving_onShell
#print axioms actual_moving_angular_onShell
end AdS5CFT4.Moduli.ChiralStaticAmbient
