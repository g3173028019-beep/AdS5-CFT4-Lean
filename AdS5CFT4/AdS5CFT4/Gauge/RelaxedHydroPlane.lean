import AdS5CFT4.Gauge.RelaxedHydroLinear
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Exact rest-frame 1-axis plane decomposition of the linearized
conformal transient stress into nine independent physical components.
The two tensor components are the difference of transverse diagonal
pressures and the off-diagonal transverse pressure. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro

structure Plane (K:Type*) where
  e : K
  v : K
  vy : K
  vz : K
  p : K
  qy : K
  qz : K
  d : K
  t : K
namespace Plane
variable {K:Type*}[Field K][CharZero K]
def vel (a:Plane K) : Space→K := ![a.v,a.vy,a.vz]
def visc (a:Plane K) : Space→Space→K :=
  ![![a.p,a.qy,a.qz],![a.qy,a.d-a.p/2,a.t],![a.qz,a.t,-a.d-a.p/2]]
theorem symmetric (a:Plane K)(i j:Space): a.visc i j=a.visc j i := by
  fin_cases i <;>fin_cases j <;>simp [visc]
theorem traceless (a:Plane K): ∑i:Space,a.visc i i=0 := by
  simp [visc,Fin.sum_univ_three];ring
def shear (a:Plane K)(i j:Space):K :=
  (if i=0 then a.vel j else 0)+(if j=0 then a.vel i else 0)-
  2/3*(if i=j then a.v else 0)
theorem shear_values (a:Plane K):
    a.shear 0 0=4*a.v/3 ∧ a.shear 0 1=a.vy ∧ a.shear 0 2=a.vz ∧
    a.shear 1 1= -2*a.v/3 ∧ a.shear 2 2= -2*a.v/3 ∧ a.shear 1 2=0 := by
  simp [shear,vel] <;>ring_nf <;>simp
/-- Actual local conservation and relaxation rows decomposed on the
chosen plane. t and x are first partial jets, a is the current state. -/
def blockRows (w η τ:K)(a pt px:Plane K):Prop:=
  pt.e+w*px.v=0 ∧ w*pt.v+px.e/3+px.p=0 ∧ τ*pt.p+a.p+4*η*px.v/3=0 ∧
  w*pt.vy+px.qy=0 ∧ τ*pt.qy+a.qy+η*px.vy=0 ∧
  w*pt.vz+px.qz=0 ∧ τ*pt.qz+a.qz+η*px.vz=0 ∧
  τ*pt.d+a.d=0 ∧ τ*pt.t+a.t=0

def actualRows (w η τ:ℝ)(a pt px:Plane ℝ):Prop:=
  (∀ν:ST, stressJet w pt.e pt.vel pt.visc 0 ν+
                stressJet w px.e px.vel px.visc (0:Space).succ ν=0) ∧
  (∀i j:Space,τ*pt.visc i j+a.visc i j+η*px.shear i j=0)

theorem actual_blocks (w η τ:ℝ)(a pt px:Plane ℝ):
    actualRows w η τ a pt px ↔ blockRows w η τ a pt px := by
  obtain ⟨h00,h0i,hi0,hij⟩:=actual_landau_blocks w pt.e pt.vel pt.visc
  obtain ⟨g00,g0i,gi0,gij⟩:=actual_landau_blocks w px.e px.vel px.visc
  constructor
  · rintro ⟨h,k⟩
    have H0:=h 0;have H1:=h (0:Space).succ;have H2:=h (1:Space).succ;have H3:=h (2:Space).succ
    rw [h00,gi0 (0:Space)] at H0
    rw [h0i (0:Space),gij (0:Space) (0:Space)] at H1
    rw [h0i (1:Space),gij (0:Space) (1:Space)] at H2
    rw [h0i (2:Space),gij (0:Space) (2:Space)] at H3
    have P:=k 0 0;have Y:=k 0 1;have Z:=k 0 2;have D:=k 1 1;have C:=k 1 2
    norm_num [vel,visc,shear] at H0 H1 H2 H3 P Y Z D C
    refine ⟨H0,?_,?_,H2,?_,H3,?_,?_,C⟩ <;>linarith
  · rintro ⟨E,V,P,Y,Q,Z,R,D,T⟩
    constructor
    · intro ν
      refine Fin.cases ?_ (fun i=>?_) ν
      · rw [h00,gi0 (0:Space)];simpa [vel] using E
      · rw [h0i i,gij (0:Space) i]
        fin_cases i
        · simpa [vel,visc,add_assoc] using V
        · simpa [vel,visc] using Y
        · simpa [vel,visc] using Z
    · intro i j;fin_cases i <;>fin_cases j <;>norm_num [visc,shear,vel] <;>linarith

#print axioms symmetric
#print axioms traceless
#print axioms actual_blocks
end Plane
end AdS5CFT4.Gauge.RelaxedHydro
