import AdS5CFT4.SUSY.TwistorPlucker
import AdS5CFT4.SUSY.ConformalBulk

/-! # A single SU(2,2) group element acts on both the AdS₅ bulk and its boundary
The bridge compares the complete six-coordinate bulk isometry, constructed
using the real exterior square, with the independently constructed fractional
linear twistor action. No restriction to named generators, or reconstruction
from ambient coordinate counts, is involved. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Plucker
open scoped Matrix
open AdS5CFT4.SUSY.Conformal
open AdS5CFT4.SUSY.ProjectiveSix
open AdS5CFT4.SUSY.Scalar
open BPS

private theorem compact_raw (M : TMat) : compactBiv M=(1/2:ℂ) • rename (changeBasis*M*changeBasis) := by
  unfold compactBiv
  rw [frame_plain_transpose]
  simp only [unitFrame,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,frame_scalar,map_smul]

set_option maxHeartbeats 650000 in
theorem compact_null (X : Ambient) : compactBiv (nullFrame X)=pack22 (compactCoords X) := by
  rw [compact_raw]
  simp only [nullFrame,changeBasis,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.neg_mul,Matrix.mul_neg]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rename_at,ix,pack22,compactCoords,Matrix.transpose_apply,eps,sigma,pauli,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Matrix.vecHead,Matrix.vecTail,Function.swap] <;> ring

theorem compact_metric : rename compactH=H4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rename_at,ix,compactH,H4,sign4,Matrix.one_apply,Matrix.diagonal_apply]

theorem compact_special {G : TMat} (hu : pseudoUnitary G) (hd : G.det=1) :
    Special22 (compactElement G) := by
  have Hn : unitFrame*compactH*unitFrame=H := by
    rw [← metric_frame,Matrix.mul_assoc,frame_square,Matrix.mul_one]
  have Hc : unitFrame*H*unitFrame=compactH := by
    rw [frame_metric,Matrix.mul_assoc,frame_square,Matrix.mul_one]
  constructor
  · rw [← compact_metric,compactElement,← rename_adjoint,← map_mul,← map_mul]
    apply congrArg rename
    calc
      _ = unitFrame*(Gᴴ*(unitFrame*compactH*unitFrame)*G)*unitFrame := by
        simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = compactH := by rw [Hn,hu,Hc]
  · have f := congrArg Matrix.det frame_square
    rw [Matrix.det_mul,Matrix.det_one] at f
    simp [compactElement,rename,Matrix.det_reindexAlgEquiv,Matrix.det_mul,hd,f]

private theorem compact_injective : Function.Injective compactBiv := by
  intro M N e
  have h := rename.injective e
  rw [frame_plain_transpose] at h
  have hh := congrArg (fun K:TMat ↦ unitFrame*K*unitFrame) h
  simpa only [Matrix.mul_assoc,frame_square,Matrix.mul_one,← Matrix.mul_assoc unitFrame unitFrame,
    Matrix.one_mul] using hh

private theorem null_injective : Function.Injective nullFrame := by
  intro X Y e
  have h:=congrArg compactBiv e
  rw [compact_null,compact_null] at h
  have hh:=congrArg readThree h
  rw [read_pack22,read_pack22] at hh
  simpa only [ambient_compact] using congrArg ambientCoords hh

theorem raw_bulk_action {G : TMat} (hu : pseudoUnitary G) (hd : G.det=1) (X : Ambient) :
    nullFrame (bulk (compactElement G) X)=G*nullFrame X*G.transpose := by
  apply compact_injective
  rw [compact_null,bulk_apply,compact_ambient,genuine_action (compact_special hu hd),
    compact_biv_covariance,compact_null]
  rfl

theorem null_scale (r : ℝ) (X : Ambient) : nullFrame (r • X)=(r:ℂ) • nullFrame X := by
  apply compact_injective
  rw [compact_null,compact_biv_scale,compact_null]
  change pack22Lin (ambientEquiv (r • X)) = (r:ℂ) • pack22Lin (ambientEquiv X)
  rw [map_smul,map_smul]
  ext i j; rfl

/-- On the affine patch the same SU(2,2) element acts in the bulk real six
and in the boundary chart, with its true lower twistor determinant as the
real, nonzero homogeneous scale. -/
theorem bulk_boundary_rays {G : TMat} (hu : pseudoUnitary G) (hd : G.det=1) (x : Vec)
    (hl : (lower G (sigma x)).det≠0) :
    let X := bulk (compactElement G) (boundary x)
    (lower G (sigma x)).det=(X.1:ℂ) ∧
      sameRay (boundary (minkowskiMap G x)) X := by
  dsimp only
  let X:=bulk (compactElement G) (boundary x)
  have e := action_on_boundary_tensor hu x hl
  rw [← raw_bulk_action hu hd] at e
  have c := congrFun (congrFun e (.inr (0:S2))) (.inr (1:S2))
  have hc : (lower G (sigma x)).det=(X.1:ℂ) := by simpa [X,nullFrame,boundary,eps] using c.symm
  refine ⟨hc,X.1,?_,?_⟩
  · intro z; apply hl; rw [hc,z,Complex.ofReal_zero]
  · apply null_injective
    rw [null_scale,← hc]; exact e

#print axioms compact_null
#print axioms raw_bulk_action
#print axioms bulk_boundary_rays
end AdS5CFT4.SUSY.Super.Plucker
