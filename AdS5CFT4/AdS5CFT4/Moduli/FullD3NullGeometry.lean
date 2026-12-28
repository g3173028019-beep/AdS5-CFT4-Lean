import AdS5CFT4.Moduli.D3FullBlackWarp
import AdS5CFT4.Moduli.D3NullGreatCircle
/-! Actual ten-dimensional asymptotically flat black D3 null
geodesic restricted to zero brane spatial momentum and an internal
great circle. The original full metric and genuine sphere tangent
are reused; no point-particle DBI or near-throat limit is substituted.
Classical metric geodesic action uses an affine parameter. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real FullBlackD3 Causal
open scoped BigOperators

def F(B C r:ℝ):ℝ:=blackf B r/sqrt (H C r)
def S(C r:ℝ):ℝ:=r^2*sqrt (H C r)
def admissible(B r:ℝ):Prop:=0<r ∧ B<r^4

theorem H_pos {C r:ℝ}(Cp:0<C)(rp:0<r):0<H C r:=by unfold H;positivity
theorem F_pos {B C r:ℝ}(Cp:0<C)(hp:admissible B r):0<F B C r:=by
  unfold F blackf
  exact div_pos (sub_pos.mpr ((div_lt_one (pow_pos hp.1 4)).2 hp.2)) (sqrt_pos.mpr (H_pos Cp hp.1))
theorem S_pos {C r:ℝ}(Cp:0<C)(rp:0<r):0<S C r:=by unfold S;positivity [H_pos Cp rp]

def extTime(t:ℝ):FourTangent:=fun i=>if i=0 then t else 0
def originalPair(B C r dt dr:ℝ)(u:D3Transverse):ℝ:=
  (sqrt (H C r))⁻¹*blackMink (blackf B r) (extTime dt) (extTime dt)+
    sqrt (H C r)*(dr^2/blackf B r+r^2*inner ℝ u u)

def lag(B C r dt dr dφ:ℝ):ℝ:=
  (-F B C r*dt^2+dr^2/F B C r+S C r*dφ^2)/2

theorem actual_pair {B C r:ℝ}(Cp:0<C)(hp:admissible B r)(dt dr:ℝ)(u:D3Transverse):
    originalPair B C r dt dr u=2*lag B C r dt dr ‖u‖:=by
  have f:0<blackf B r:=by unfold blackf;exact sub_pos.mpr ((div_lt_one (pow_pos hp.1 4)).2 hp.2)
  have h:=sqrt_pos.mpr (H_pos Cp hp.1)
  unfold originalPair lag F S
  rw [real_inner_self_eq_norm_sq]
  simp [blackMink,extTime,Fin.sum_univ_four]
  field_simp [h.ne',f.ne'] <;>ring

def energy(B C r dt:ℝ):ℝ:=F B C r*dt
def spin(C r dφ:ℝ):ℝ:=S C r*dφ
def radialMomentum(B C r dr:ℝ):ℝ:=dr/F B C r

theorem time_momentum(B C r dt dr dφ:ℝ):HasDerivAt (fun t=>lag B C r t dr dφ) (-energy B C r dt) dt:=by
  unfold lag energy
  convert (((((hasDerivAt_id' dt).pow 2).const_mul (-F B C r)).add_const (dr^2/F B C r)).add_const (S C r*dφ^2)).div_const 2 using 1 <;>ring
theorem angular_momentum(B C r dt dr dφ:ℝ):HasDerivAt (fun t=>lag B C r dt dr t) (spin C r dφ) dφ:=by
  unfold lag spin
  convert ((((hasDerivAt_id' dφ).pow 2).const_mul (S C r)).const_add (-F B C r*dt^2+dr^2/F B C r)).div_const 2 using 1 <;>ring
theorem radial_momentum(B C r dt dr dφ:ℝ):HasDerivAt (fun t=>lag B C r dt t dφ) (radialMomentum B C r dr) dr:=by
  unfold lag radialMomentum
  convert (((((hasDerivAt_id' dr).pow 2).div_const (F B C r)).const_add (-F B C r*dt^2)).add_const (S C r*dφ^2)).div_const 2 using 1 <;>ring

theorem noether_cyclic(B C:ℝ)(r dt dφ:ℝ→ℝ)
    (T:∀s,HasDerivAt (fun t=>-energy B C (r t) (dt t)) 0 s)
    (J:∀s,HasDerivAt (fun t=>spin C (r t) (dφ t)) 0 s):
    ∀s,energy B C (r s) (dt s)=energy B C (r 0) (dt 0) ∧
      spin C (r s) (dφ s)=spin C (r 0) (dφ 0):=by
  have Dzero : ∀ (f:ℝ→ℝ), (∀s,HasDerivAt f 0 s)→∀s,f s=f 0:=by
    intro f D s
    have A:ContinuousOn f (Set.Icc (min s 0) (max s 0)):=fun t _=>(D t).continuousAt.continuousWithinAt
    have B:=constant_of_has_deriv_right_zero A (fun t _=>(D t).hasDerivWithinAt)
    exact (B s ⟨min_le_left _ _,le_max_left _ _⟩).trans (B 0 ⟨min_le_right _ _,le_max_right _ _⟩).symm
  intro s
  exact ⟨neg_injective (Dzero _ T s),Dzero _ J s⟩

def potential(B C r:ℝ):ℝ:=F B C r/S C r

theorem actual_radial_constraint {B C r:ℝ}(Cp:0<C)(hp:admissible B r)
    (dt dr dφ:ℝ)(h:lag B C r dt dr dφ=0):
    dr^2=energy B C r dt^2-spin C r dφ^2*potential B C r:=by
  have fp:=F_pos Cp hp
  have sp:=S_pos Cp hp.1
  unfold lag at h
  have J:dr^2/F B C r=F B C r*dt^2-S C r*dφ^2:=by linarith
  unfold energy spin potential
  calc
    dr^2=F B C r*(dr^2/F B C r):=by field_simp [fp.ne']
    _=_:=by rw [J];field_simp [sp.ne'] <;> ring

#print axioms actual_pair
#print axioms time_momentum
#print axioms angular_momentum
#print axioms noether_cyclic
#print axioms actual_radial_constraint
end AdS5CFT4.Moduli.FullBlackD3.Null
