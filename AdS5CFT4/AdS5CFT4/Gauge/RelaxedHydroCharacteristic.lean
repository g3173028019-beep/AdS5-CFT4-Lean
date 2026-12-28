import AdS5CFT4.Gauge.RelaxedHydroPlane
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! All real propagation directions at a flat isotropic rest point have
the same principal spectrum under spatial rotation; this file uses the
chosen x-axis decomposition. Principal symbol ignores the lower-order
relaxation damping, not the time derivative of the viscous stress. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro.Plane
def zero (K:Type*)[Zero K]:Plane K:=⟨0,0,0,0,0,0,0,0,0⟩
def scale {K:Type*}[Mul K](c:K)(a:Plane K):Plane K:=
  ⟨c*a.e,c*a.v,c*a.vy,c*a.vz,c*a.p,c*a.qy,c*a.qz,c*a.d,c*a.t⟩
def principal (w η τ c:ℝ)(a:Plane ℝ):Prop:=
  blockRows w η τ (zero ℝ) (scale (-c) a) a
def shearSpeedSq(w η τ:ℝ):ℝ:=η/(w*τ)
def soundSpeedSq(w η τ:ℝ):ℝ:=1/3+4/3*shearSpeedSq w η τ
theorem characteristic_necessity {w η τ:ℝ}(hw:0<w)(hτ:0<τ)(a:Plane ℝ)(ha:a≠zero ℝ)
    (c:ℝ)(h:principal w η τ c a):
    c=0 ∨ c^2=shearSpeedSq w η τ ∨ c^2=soundSpeedSq w η τ :=by
  by_cases hc:c=0
  · exact Or.inl hc
  · right
    rcases h with ⟨E,V,P,Y,Q,Z,R,D,T⟩
    simp [scale,zero] at E V P Y Q Z R D T
    have S:(w*τ*c^2-w*τ/3-4*η/3)*a.v=0:=by linear_combination -(τ/3)*E-(c*τ)*V-P
    have S₁:(w*τ*c^2-η)*a.vy=0:=by linear_combination -c*τ*Y-Q
    have S₂:(w*τ*c^2-η)*a.vz=0:=by linear_combination -c*τ*Z-R
    by_cases hy:c^2=shearSpeedSq w η τ
    · exact Or.inl hy
    · right
      by_contra hs
      have hy':w*τ*c^2-η≠0:=by
        intro A;apply hy;unfold shearSpeedSq;apply (eq_div_iff (mul_ne_zero hw.ne' hτ.ne')).2;nlinarith
      have hs':w*τ*c^2-w*τ/3-4*η/3≠0:=by
        intro A;apply hs;unfold soundSpeedSq shearSpeedSq
        field_simp [hw.ne',hτ.ne']
        nlinarith
      have hv: a.v=0:=(mul_eq_zero.mp S).resolve_left hs'
      have hxy:a.vy=0:=(mul_eq_zero.mp S₁).resolve_left hy'
      have hxz:a.vz=0:=(mul_eq_zero.mp S₂).resolve_left hy'
      rw [hv,mul_zero,add_zero] at E
      have he:a.e=0:=(mul_eq_zero.mp (neg_eq_zero.mp E)).resolve_left hc
      rw [hv,he] at V; norm_num at V
      rw [hxy] at Y;norm_num at Y
      rw [hxz] at Z;norm_num at Z
      have hd:a.d=0:=by simpa [hτ.ne',hc] using D
      have ht:a.t=0:=by simpa [hτ.ne',hc] using T
      apply ha
      cases a;simp_all [zero]

theorem actual_shear_modes {w η τ c:ℝ}(hw:0<w)(hτ:0<τ)(h:c^2=shearSpeedSq w η τ):
    principal w η τ c ⟨0,0,1,0,0,w*c,0,0,0⟩ ∧
    principal w η τ c ⟨0,0,0,1,0,0,w*c,0,0⟩ :=by
  have E:w*τ*c^2=η:=by unfold shearSpeedSq at h;field_simp [hw.ne',hτ.ne'] at h;nlinarith
  constructor <;>unfold principal blockRows scale zero <;>simp <;>nlinarith

theorem actual_sound_mode {w η τ c:ℝ}(hw:0<w)(hτ:0<τ)(h:c^2=soundSpeedSq w η τ):
    principal w η τ c ⟨w,c,0,0,4*η/(3*τ),0,0,0,0⟩ :=by
  have E:w*c^2=w/3+4*η/(3*τ):=by
    unfold soundSpeedSq shearSpeedSq at h
    field_simp [hw.ne',hτ.ne'] at h ⊢
    nlinarith
  unfold principal blockRows scale zero
  simp
  refine ⟨by ring,?_,?_⟩
  · nlinarith
  · field_simp [hτ.ne'];ring

theorem actual_zero_modes(w η τ x y z:ℝ):
    principal w η τ 0 ⟨x,0,0,0,-x/3,0,0,y,z⟩ :=by
  simp [principal,blockRows,scale,zero];ring

#print axioms characteristic_necessity
#print axioms actual_shear_modes
#print axioms actual_sound_mode
#print axioms actual_zero_modes
end AdS5CFT4.Gauge.RelaxedHydro.Plane
