import AdS5CFT4.Gauge.FreeMaxwellShear
import AdS5CFT4.Protected.TwoFormSourceBoundary
/-! Free four-dimensional field-strength readout from the actual
Feynman-gauge covariance and both derivatives. Reuse the independent
Gauge lane's Green derivative rather than assigning a two-form
inversion tensor by conformal guess. Off coincident points the
antisymmetrized field has precisely the same original inversion
bitensor as the external AdS two-form response. Canonical free
normalization and no interacting QFT assertion are explicit. -/
noncomputable section
namespace AdS5CFT4.Protected.TwoFormFree
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector
open AdS5CFT4.Protected.Witten MaxwellSource TwoFormSource
open Real
def covD(κ:ℝ)(r:Point)(a b c d:Space):ℝ:=(delta b d:ℝ)*(-part a (part c (G κ)) r)
def fullFF(κ:ℝ)(r:Point)(a b c d:Space):ℝ:=
 covD κ r a b c d-covD κ r a b d c-covD κ r b a c d+covD κ r b a d c
def invert4(r:Point)(a b:Space):ℝ:=(delta a b:ℝ)-2*r a*r b/rSquare r
def antisym4(r:Point)(a b c d:Space):ℝ:=invert4 r a c*invert4 r b d-invert4 r a d*invert4 r b c
/-- The independently differentiated original F=dA covariance,
not a scalar-propagator ansatz for tensor indices. -/
theorem actual_FF(κ:ℝ)(r:Point)(hr:rSquare r≠0)(a b c d:Space):
 fullFF κ r a b c d=4*κ/(rSquare r)^2*antisym4 r a b c d:=by
 unfold fullFF covD antisym4 invert4
 simp_rw [green_cross κ r hr]
 field_simp [hr]
 ring
lemma axial_full(κ t:ℝ)(a b c d:Space):fullFF κ (axis t) a b c d=FF κ t a b c d:=rfl
def canonicalκ:ℝ:=1/(4*π^2)
lemma canonical_FF(r:Point)(hr:rSquare r≠0)(a b c d:Space):
 fullFF canonicalκ r a b c d=antisym4 r a b c d/(π^2*(rSquare r)^2):=by
 rw [actual_FF _ _ hr]
 unfold canonicalκ;ring
/-- Actual tensor equivalence with the same AdS5 independent
coordinate inversion field. -/
def displacement(u a:E4):Point:=fun i=>u i-a i
lemma radius_original(u a:E4):rSquare (displacement u a)=dist u a^2:=by
 rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2 (fun _:Fin 4=>ℝ)]
 unfold rSquare displacement
 apply Finset.sum_congr rfl;intro i _
 rw [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
lemma tensor_original(u a:E4)(i j:Idx):invert4 (displacement u a) i j=ProcaSource.inversionTensor u a i j:=by
 unfold invert4
 rw [radius_original]
 rfl
lemma anti_original(u a:E4)(i j r s:Idx):antisym4 (displacement u a) i j r s=bdyAnti u a i j r s:=by
 unfold antisym4 bdyAnti
 simp_rw [tensor_original]
theorem exact_boundary_FF{u a:E4}(h:u≠a)(i j r s:Idx):
 fullFF canonicalκ (displacement u a) i j r s=bdyAnti u a i j r s/(π^2*dist u a^4):=by
 have H:rSquare (displacement u a)≠0:=by rw [radius_original];exact pow_ne_zero _ (dist_pos.mpr h).ne'
 rw [canonical_FF _ H,anti_original,radius_original,←pow_mul]
/-- Euclidean chiral pair at a separated time axis. Same chirality
vanishes and opposite chirality is nonzero, because inversion
reverses the boundary orientation. -/
def chiralFF(t ε η:ℝ):ℝ:=
 (fullFF canonicalκ (axis t) 0 1 0 1+η*fullFF canonicalκ (axis t) 0 1 2 3+
  ε*fullFF canonicalκ (axis t) 2 3 0 1+ε*η*fullFF canonicalκ (axis t) 2 3 2 3)/4
theorem actual_chiral_FF(t ε η:ℝ)(ht:t≠0):chiralFF t ε η=(ε*η-1)/(4*π^2*t^4):=by
 unfold chiralFF
 have H:rSquare (axis t)≠0:=by rw [axis_rSquare];exact pow_ne_zero _ ht
 simp_rw [canonical_FF _ H]
 unfold antisym4 invert4 axis
 norm_num [delta,axis_rSquare,show rSquare (fun μ:Space=>if μ=0 then t else 0)=t^2 from axis_rSquare t]
 field_simp [ht,Real.pi_ne_zero] <;>ring
lemma same_chirality_zero(t:ℝ)(ht:t≠0)(ε:ℝ)(hε:ε^2=1):chiralFF t ε ε=0:=by
 rw [actual_chiral_FF _ _ _ ht,←pow_two,hε];simp
lemma opposite_chirality(t:ℝ)(ht:t≠0):chiralFF t 1 (-1)= -1/(2*π^2*t^4):=by
 rw [actual_chiral_FF _ _ _ ht];ring
end AdS5CFT4.Protected.TwoFormFree
#print axioms AdS5CFT4.Protected.TwoFormFree.actual_FF
#print axioms AdS5CFT4.Protected.TwoFormFree.exact_boundary_FF
#print axioms AdS5CFT4.Protected.TwoFormFree.actual_chiral_FF
