import AdS5CFT4.Gauge.KKNonlinearTHorizontal
import AdS5CFT4.Gauge.KKNonlinearTAngularBounds
import AdS5CFT4.Gauge.KKScalarRoundSlice
/-! Bind the local ADM metric jets to the literal original
round-point scalar uplift T(t)=1+tX, Y fixed in a horizontal
B=0 normal direction. The actual fibre derivative uses the
previously checked arbitrary T horizontal ordinary jets.
The matrix extension off t=0 is affine only to read the first
jet; determinant-one tangent Tr X=0 is imposed separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open AdS5CFT4.Gauge.IIBLinear (EntryJet)
open scoped BigOperators Matrix
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def roundScalarPath(X:Mat)(t:ℝ):Mat:=(1:Mat)+t•X
theorem actual_round_T_jet(X:Mat):EntryJet (roundScalarPath X) X 0:=by
  intro i j
  simpa [roundScalarPath,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (X i j)).const_add ((1:Mat) i j)

theorem actual_round_warp_jet(X:Mat)(y:Vec)(hy:unit y):
    HasDerivAt (fun t:ℝ=>sqrt (delta (roundScalarPath X t) y)) (delta X y/2) 0:=by
  have E:delta (1:Mat) y=1:=by unfold delta action;rw [Matrix.one_mulVec];exact hy
  have J:HasDerivAt (fun t:ℝ=>delta (roundScalarPath X t) y) (delta X y) 0:=by
    unfold roundScalarPath
    simp_rw [actual_delta_add,E]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (delta X y)).const_add 1
  have S:=J.sqrt (by simp [roundScalarPath,E])
  simpa [roundScalarPath,E] using S

theorem frame_pair_entry(C:Mat)(V:Matrix I κ ℝ)(i j:κ):
    (Vᵀ*C*V) i j=matPair C (fun k=>V k i) (fun k=>V k j):=by
  rw [Matrix.mul_assoc]
  unfold matPair dot action
  rfl

theorem actual_round_original_fibre_jet(X:Mat)(y:Vec)(hy:unit y)(V:Matrix I κ ℝ)(L:ℝ)(i j:κ):
    HasDerivAt (fun t:ℝ=>
      fibrePair L (roundScalarPath X t) y (fun k=>V k i) (fun k=>V k j))
      (L^2*roundTangentD X y V i j) 0:=by
  have E:delta (1:Mat) y=1:=by
    unfold delta action
    rw [Matrix.one_mulVec]
    exact hy
  have B:skew (0:Mat):=by simp [skew]
  have Y:∀k:I,HasDerivAt (fun _:ℝ=>y k) (-action (0:Mat) y k) 0:=by
    intro k
    simpa [action] using hasDerivAt_const (0:ℝ) (y k)
  have U:∀k:I,HasDerivAt (fun _:ℝ=>V k i) (-action (0:Mat) (fun a=>V a i) k) 0:=by
    intro k
    simpa [action] using hasDerivAt_const (0:ℝ) (V k i)
  have W:∀k:I,HasDerivAt (fun _:ℝ=>V k j) (-action (0:Mat) (fun a=>V a j) k) 0:=by
    intro k
    simpa [action] using hasDerivAt_const (0:ℝ) (V k j)
  have J:=actual_horizontal_fibre_jet (Ts:=roundScalarPath X) (y:=fun _=>y) (u:=fun _ k=>V k i)
    (v:=fun _ k=>V k j) (Td:=X) (B:=0) (t:=0) B (actual_round_T_jet X)
      (by simp [roundScalarPath]) (by simp [roundScalarPath,E]) Y U W L
  dsimp at J
  have F:roundTangentD X y V i j=
      matPair (-X) (fun k=>V k i) (fun k=>V k j)-
        delta X y/2*matPair (1:Mat) (fun k=>V k i) (fun k=>V k j):=by
    unfold roundTangentD fibreDerivativeForm relativeWarp
    have Q:qWarp (1:Mat) y=1:=E
    rw [Q]
    simp only [inv_one,mul_one,one_mul,div_one]
    rw [frame_pair_entry,matPair_sub]
    have H:matPair ((qWarp X y/2)•(1:Mat)) (fun k=>V k i) (fun k=>V k j)=
        qWarp X y/2*matPair (1:Mat) (fun k=>V k i) (fun k=>V k j):=by
      unfold matPair action
      rw [Matrix.smul_mulVec,dot_smul_right]
    rw [H]
    rfl
  rw [F]
  simpa [roundScalarPath,E,horizontalScalar,covPart,matrixBracket] using J
#print axioms actual_round_warp_jet
#print axioms actual_round_original_fibre_jet
end AdS5CFT4.Gauge.KKNonAbelian
