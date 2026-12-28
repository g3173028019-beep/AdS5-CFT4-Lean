import AdS5CFT4.Gauge.MagneticWallEquations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! # The expanding Einstein constraint and its magnetic infrared and UV faces
In AdS units m=B²/W², v=(log W)'/2 and u=(log|g_zz|)'/2. The square root
selects u+2v>0; the other sign does not furnish the AdS UV orientation.
Keeping m dynamical is essential: freezing it everywhere would leave only
the magnetic product. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set
abbrev E:=ℝ×ℝ
def box:Set E:=Icc (0,0) (12,1)
def rad (m v:ℝ):=6+3*v^2-m/4
def U (m v:ℝ):= -2*v+sqrt (rad m v)
def f (x:E):E:=(-4*x.1*x.2,vEq (U x.1 x.2) x.2 x.1)
theorem rad_pos {m v:ℝ} (hm:m≤12):0<rad m v:=by unfold rad;nlinarith [sq_nonneg v]
theorem branch {u v m:ℝ} (h:m≤12) (a:0<u+2*v):
    rr u v m=0 ↔ u=U m v:=by
  have r:=sq_sqrt (rad_pos (v:=v) h).le;have p:=sqrt_pos.mpr (rad_pos (v:=v) h)
  unfold rr U at *;unfold rad at *;constructor
  · intro c;have e:(u+2*v)^2=(sqrt (6+3*v^2-m/4))^2:=by nlinarith
    linarith [(sq_eq_sq₀ a.le p.le).mp e]
  · rintro rfl;nlinarith
theorem on_constraint {m v:ℝ} (h:m≤12):rr (U m v) v m=0:=
  (branch h (by unfold U;linarith [sqrt_pos.mpr (rad_pos (v:=v) h)])).mpr rfl
theorem constraint_transport (u v m:ℝ):
    (2*u+4*v)*aEq u v m+(4*u+2*v)*vEq u v m-m*v= -4*(u+v)*rr u v m:=by
  unfold rr aEq vEq;ring
theorem reconstructed_jet {m v:ℝ→ℝ} {x:ℝ} (h:m x≤12)
    (M:HasDerivAt m (-4*m x*v x) x) (V:HasDerivAt v (vEq (U (m x) (v x)) (v x) (m x)) x):
    HasDerivAt (fun t=>U (m t) (v t)) (aEq (U (m x) (v x)) (v x) (m x)) x:=by
  let A:=U (m x) (v x)
  have p:=rad_pos (v:=v x) h
  have D:=((((V.pow 2).const_mul 3).const_add 6).sub (M.div_const 4)).sqrt p.ne'
  have R:HasDerivAt (fun t=>U (m t) (v t)) (-2*vEq A (v x) (m x) +
      (3*(2*(v x)*vEq A (v x) (m x))-(-4*m x*v x)/4)/(2*sqrt (rad (m x) (v x)))) x:=by
    apply ((V.const_mul (-2)).fun_add D).congr_deriv;unfold rad;dsimp [A];ring
  apply R.congr_deriv
  have c:=constraint_transport A (v x) (m x);rw [on_constraint h,mul_zero] at c
  have co:A+2*v x=sqrt (rad (m x) (v x)):=by unfold A U;ring
  field_simp [(sqrt_pos.mpr p).ne'];rw [←co];linear_combination (norm:=ring_nf) -c <;> dsimp [A] <;>ring
theorem smooth_region :ContDiffOn ℝ 1 f box:=by
  intro x hx
  have h:x.1≤12:=hx.2.1
  unfold f U vEq rad
  fun_prop (disch:=exact (rad_pos (v:=x.2) h).ne')
theorem face (m v:ℝ) (m0:0≤m) (mt:m≤12) (v0:0≤v) (vt:v≤1):
    (f (m,0)).2=4-m/3 ∧ (f (m,1)).2≤0 ∧
    4-m/3-6*v≤(f (m,v)).2 ∧ 2*(1-v)-m/3≤(f (m,v)).2:=by
  have p:=rad_pos (v:=v) mt;have sq:=sq_sqrt p.le
  have sv:0≤sqrt (rad m v):=sqrt_nonneg _
  have le:sqrt (rad m v)≤3:=by unfold rad at *;nlinarith [mul_nonneg v0 (sub_nonneg.mpr vt)]
  have p1:=rad_pos (v:=1) mt;have sq1:=sq_sqrt p1.le
  have l:3-m/6≤sqrt (rad m 1):=by
    have s:=sqrt_nonneg (rad m 1);unfold rad at *;nlinarith [mul_nonneg m0 (show 0≤27-m by linarith),sq_nonneg (3-m/6-sqrt (6+3*1^2-m/4))]
  simp only [f,vEq,U,Prod.fst,Prod.snd]
  refine ⟨by ring,by linarith,by nlinarith [mul_nonneg v0 (sub_nonneg.mpr le),sq_nonneg v],?_⟩
  nlinarith [mul_nonneg v0 (sub_nonneg.mpr le),sq_nonneg (1-v)]
theorem fixed_points {m v:ℝ} (x:(m,v)∈box):
    f (m,v)=0 ↔ (m=12 ∧ v=0) ∨ (m=0 ∧ v=1):=by
  have n:0≤m:=x.1.1;have k:m≤12:=x.2.1;have l:0≤v:=x.1.2;have w:v≤1:=x.2.2
  constructor
  · intro e;have a:=congrArg Prod.fst e;have b:=congrArg Prod.snd e
    change -4*m*v=0 at a;change (f (m,v)).2=0 at b
    rcases mul_eq_zero.mp a with a|a
    · have z:m=0:=by rcases mul_eq_zero.mp a with q|q;norm_num at q;exact q
      right;refine ⟨z,?_⟩;have h:=(face m v n k l w).2.2.2;rw [b,z] at h;linarith
    · left;rw [a,(face m 0 n k (by norm_num) (by norm_num)).1] at b;exact ⟨by linarith,a⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>norm_num [f,U,rad,vEq]
#print axioms reconstructed_jet
#print axioms face
#print axioms fixed_points
end AdS5CFT4.Gauge.MagneticWall.Flow
