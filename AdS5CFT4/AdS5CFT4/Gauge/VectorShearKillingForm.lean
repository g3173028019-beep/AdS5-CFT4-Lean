import AdS5CFT4.Gauge.VectorShearKomar
import AdS5CFT4.Moduli.D3BlackThermal

/-! # The actual Killing two-form in a sheared KK metric

For ds²=h_ab dxᵃdxᵇ + W(dy+A)² the metric dual of the transverse Killing
field is K♭=W(dy+A). Horizontal inverse-metric rows annihilate dy+A.
Consequently all derivatives of W cancel from the horizontal projection
of dK♭, leaving W times the curl of A. With the actual D3 EF inverse this
produces powers (r/L)^5 and (r/L)^3 including the off-diagonal EF term. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorKomar
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
def ssum (f : Option ι→ℝ) := f none+∑i,f (some i)
def θ (A : ι→ℝ) : Option ι→ℝ | none => 1 | some i => A i
def hrow (g : Metric ι) (A : ι→ℝ) (i : ι) : Option ι→ℝ
  | none => -(∑k,g i k*A k) | some k => g i k
def prCov (u : ι→ℝ) : Option ι→ℝ | none => 0 | some i => u i
def prTwo (f : Metric ι) : Option ι→Option ι→ℝ | some i,some j => f i j | _,_ => 0

theorem theta_horizontal (g : Metric ι) (A : ι→ℝ) (i : ι) : ssum (fun a=>hrow g A i a*θ A a)=0 := by
  simp [ssum,hrow,θ]
private theorem ss_add (f g : Option ι→ℝ) : ssum (fun a=>f a+g a)=ssum f+ssum g := by
  simp [ssum,Finset.sum_add_distrib];ring
private theorem ss_sub (f g : Option ι→ℝ) : ssum (fun a=>f a-g a)=ssum f-ssum g := by
  simp [ssum,Finset.sum_sub_distrib];ring
private theorem ss_mul (k : ℝ) (f : Option ι→ℝ) : ssum (fun a=>k*f a)=k*ssum f := by
  simp [ssum,Finset.mul_sum,mul_add]

/-- Coordinate components of the exterior derivative d(Wθ)=dW∧θ+W dA. -/
def dK (W : ℝ) (dW A : ι→ℝ) (f : Metric ι) (a b : Option ι) :=
  prCov dW a*θ A b-θ A a*prCov dW b+W*prTwo f a b

theorem horizontal_Komar (g : Metric ι) (A dW : ι→ℝ) (W : ℝ) (f : Metric ι) (i j : ι) :
    ssum (fun a=>hrow g A i a*ssum (fun b=>hrow g A j b*dK W dW A f a b))=
      W*∑a,g i a*∑b,g j b*f a b := by
  have h (a : Option ι) : ssum (fun b=>hrow g A j b*dK W dW A f a b)=
      -(θ A a*ssum (fun b=>hrow g A j b*prCov dW b)) + W*ssum (fun b=>hrow g A j b*prTwo f a b) := by
    simp_rw [dK,show ∀ b,hrow g A j b*(prCov dW a*θ A b-θ A a*prCov dW b+W*prTwo f a b)=
      prCov dW a*(hrow g A j b*θ A b)-θ A a*(hrow g A j b*prCov dW b)+W*(hrow g A j b*prTwo f a b) by intro b;ring]
    rw [ss_add,ss_sub,ss_mul,ss_mul,ss_mul,theta_horizontal]; ring
  let n := ssum (fun b=>hrow g A j b*prCov dW b)
  simp_rw [h]
  change ssum (fun a=>hrow g A i a*(-(θ A a*n)+W*ssum (fun b=>hrow g A j b*prTwo f a b)))=_
  rw [show (fun a=>hrow g A i a*(-(θ A a*n)+W*ssum (fun b=>hrow g A j b*prTwo f a b)))=
    (fun a=>(-n)*(hrow g A i a*θ A a)+W*(hrow g A i a*ssum (fun b=>hrow g A j b*prTwo f a b))) by funext a;ring]
  rw [ss_add,ss_mul,theta_horizontal,ss_mul,mul_zero,zero_add]
  simp [ssum,prTwo,hrow]

open AdS5CFT4.Moduli.Black
open Ix
/-- The chosen fibre is spatial y=x¹. The four base directions are (v,r,x⁰,x²). -/
def baseIx : Fin 4→Ix := ![v,r,x 0,x 2]
def gInv (L u F : ℝ) : Metric (Fin 4) := fun i j => inverse L u F (baseIx i) (baseIx j)
def curl (V' X' E : ℝ) : Metric (Fin 4) := ![![0,-V',E,0],![V',0,X',0],![-E,-X',0,0],![0,0,0,0]]
def current (L u F V' X' E : ℝ) (i j : Fin 4) :=
  (u/L)^3*((u/L)^2*∑a,gInv L u F i a*∑b,gInv L u F j b*curl V' X' E a b)

theorem three_currents {L u : ℝ} (hL : 0<L) (hu : 0<u) (F V' X' E : ℝ) :
    current L u F V' X' E 0 1=(u/L)^5*V' ∧ current L u F V' X' E 0 2=(u/L)^3*X' ∧
    current L u F V' X' E 1 2=(u/L)^3*(F*X'+E) := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [current,gInv,baseIx,curl,inverse,Fin.sum_univ_four,hL.ne',hu.ne']
  all_goals field_simp [hL.ne',hu.ne'] <;> first | ring | simp

#print axioms horizontal_Komar
#print axioms three_currents
end AdS5CFT4.Gauge.VectorKomar
