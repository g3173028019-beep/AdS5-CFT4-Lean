import AdS5CFT4.Perturbative.HodgesSoftMatrix
import Mathlib.Topology.Instances.Matrix

/-! Actual leading holomorphic soft limit of the
momentum-conserving Hodges tree gravitational MHV
determinant. All entries of the scaled matrix are
continuous functions of complex ε, including ε=0.
The punctured limit of ε³ times the raw determinant
is consequently its genuine block-triangular readout,
not a formal singular power count. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HodgesSoft
open Matrix Finset Filter Set AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual MHVSoft
open scoped BigOperators Topology
variable {n m:ℕ}

theorem dotted_cont(d:Data n)(i:Fin n)(a:Fin 2):Continuous (fun ε:ℂ=>dotted d ε i a):=by
  have A:Continuous (fun ε:ℂ=>if i=d.l then (-ε)*coeffL (d.u d.l) (d.u d.r) d.s*d.t a else 0):=by
    by_cases H:i=d.l
    · simp only [H,if_true]
      exact (continuous_id.neg.mul_const _).mul_const _
    · simp only [H,if_false]
      exact continuous_const
  have B:Continuous (fun ε:ℂ=>if i=d.r then (-ε)*coeffR (d.u d.l) (d.u d.r) d.s*d.t a else 0):=by
    by_cases H:i=d.r
    · simp only [H,if_true]
      exact (continuous_id.neg.mul_const _).mul_const _
    · simp only [H,if_false]
      exact continuous_const
  exact (continuous_const.add A).add B

theorem dotted_angle_cont(d:Data n)(i j:Fin n):
    Continuous (fun ε:ℂ=>angle (dotted d ε i) (dotted d ε j)):=by
  unfold angle
  exact ((dotted_cont d i 0).mul (dotted_cont d j 1)).sub
    ((dotted_cont d i 1).mul (dotted_cont d j 0))

theorem dotted_softR_cont(d:Data n)(i:Fin n):
    Continuous (fun ε:ℂ=>angle (dotted d ε i) d.t):=by
  unfold angle
  exact ((dotted_cont d i 0).mul_const (d.t 1)).sub ((dotted_cont d i 1).mul_const (d.t 0))

theorem dotted_softL_cont(d:Data n)(i:Fin n):
    Continuous (fun ε:ℂ=>angle d.t (dotted d ε i)):=by
  unfold angle
  exact ((dotted_cont d i 1).const_mul (d.t 0)).sub ((dotted_cont d i 0).const_mul (d.t 1))

theorem ratioR_cont(d:Data n)(i:Fin n):Continuous (fun ε:ℂ=>ratioR d ε i):=
  (dotted_softR_cont d i).div_const _
theorem ratioL_cont(d:Data n)(i:Fin n):Continuous (fun ε:ℂ=>ratioL d ε i):=
  (dotted_softL_cont d i).div_const _

theorem diagSoft_cont(d:Data n):Continuous (diagSoft d):=by
  change Continuous (fun ε:ℂ=> -(∑i:Fin n,ratioL d ε i*refWeight (d.u i) d.x d.y/refWeight d.s d.x d.y))
  exact (continuous_finsetSum _ (fun i _=>((ratioL_cont d i).mul_const _).div_const _)).neg

theorem hardEntry_cont(d:Data n)(i j:Fin n):Continuous (fun ε:ℂ=>hardEntry d ε i j):=by
  by_cases H:i=j
  · subst j
    simp only [hardEntry,hodgesEntry,if_true]
    apply Continuous.neg
    apply continuous_finsetSum
    intro p _
    by_cases P:p=i
    · simp only [P,if_true];exact continuous_const
    · simp only [P,if_false]
      exact (((dotted_angle_cont d i p).div_const _).mul_const _).div_const _
  · simp only [hardEntry,hodgesEntry,H,if_false]
    exact (dotted_angle_cont d i j).div_const _

theorem hardCorrected_cont(d:Data n)(keep:Fin m↪Fin n)(i j:Fin m):
    Continuous (fun ε:ℂ=>hardCorrected d keep ε i j):=by
  unfold hardCorrected
  by_cases H:i=j
  · simp only [H,if_true]
    exact (hardEntry_cont d (keep j) (keep j)).sub
      (((continuous_id.mul (ratioR_cont d (keep j))).mul_const _).div_const _)
  · simp only [H,if_false,sub_zero]
    exact hardEntry_cont d (keep i) (keep j)

theorem scaledReduced_cont(d:Data n)(keep:Fin m↪Fin n):Continuous (scaledReduced d keep):=by
  apply continuous_matrix
  intro i j
  cases i with
  | inl i=>cases j with
    | inl j=>exact hardCorrected_cont d keep i j
    | inr j=>exact ratioR_cont d (keep i)
  | inr i=>cases j with
    | inl j=>exact continuous_id.mul (ratioL_cont d (keep j))
    | inr j=>exact diagSoft_cont d

theorem actual_raw_soft_det_limit(d:Data n)(keep:Fin m↪Fin n):
    Tendsto (fun ε:ℂ=>ε^3*(rawReduced d keep ε).det) (𝓝[≠] (0:ℂ))
      (𝓝 (-(softWeight d.u d.v d.s d.t d.x d.y)*(hardBlock d keep).det)):=by
  have T:Tendsto (fun ε:ℂ=>(scaledReduced d keep ε).det) (𝓝[≠] (0:ℂ)) (𝓝 ((scaledReduced d keep 0).det)):=
    ((scaledReduced_cont d keep).matrix_det.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  rw [determinant_at_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε E
  exact actual_scaled_det d keep ε E

/-- Physical fixed deletion of the first three hard
rows and columns. Hodges Eq. 6 has sign (-1)^(N+1),
equal to (-1)^m when N=3+m. The soft sign from its
diagonal is therefore cancelled by the added-leg
overall sign (same cyclic-independent conventions). -/
def kept(m:ℕ):Fin m↪Fin (3+m):=Fin.natAddEmb 3

def prefactor(d:Data (3+m))(r q:Fin (3+m)):ℂ:=
  angle (d.u r) (d.u q)^8/
   (angle (d.u 0) (d.u 1)*angle (d.u 1) (d.u 2)*angle (d.u 2) (d.u 0))^2

def physicalHard(d:Data (3+m))(r q:Fin (3+m)):ℂ:=
  (-1:ℂ)^m*(hardBlock d (kept m)).det*prefactor d r q

def physicalSoft(d:Data (3+m))(r q:Fin (3+m))(ε:ℂ):ℂ:=
  (-1:ℂ)^(m+1)*(rawReduced d (kept m) ε).det*prefactor d r q

theorem actual_Hodges_soft(d:Data (3+m))(r q:Fin (3+m)):
    Tendsto (fun ε:ℂ=>ε^3*physicalSoft d r q ε) (𝓝[≠] (0:ℂ))
      (𝓝 (softWeight d.u d.v d.s d.t d.x d.y*physicalHard d r q)):=by
  have T:=(actual_raw_soft_det_limit d (kept m)).const_mul
    ((-1:ℂ)^(m+1)*prefactor d r q)
  have E(ε:ℂ):((-1:ℂ)^(m+1)*prefactor d r q)*
      (ε^3*(rawReduced d (kept m) ε).det)=ε^3*physicalSoft d r q ε:=by
    unfold physicalSoft;ring
  have U:=T.congr' (Eventually.of_forall E)
  convert U using 1
  unfold physicalHard
  rw [pow_succ]
  ring

theorem unchanged_physical_prefactor(d:Data (3+m))(r q:Fin (3+m))(ε:ℂ):
    angle (fullU d ε r.castSucc) (fullU d ε q.castSucc)^8/
      (angle (fullU d ε (0:Fin (3+m)).castSucc) (fullU d ε (1:Fin (3+m)).castSucc)*
       angle (fullU d ε (1:Fin (3+m)).castSucc) (fullU d ε (2:Fin (3+m)).castSucc)*
       angle (fullU d ε (2:Fin (3+m)).castSucc) (fullU d ε (0:Fin (3+m)).castSucc))^2=
    prefactor d r q:=by
  have Z:fullU d ε 0=d.u 0:=u_hard d ε 0
  simp [u_hard,Z,prefactor]

theorem actual_graviton_family(d:Data (3+m))(r q:Fin (3+m))
    (P:∀α a,Ward.totalP d.u d.v α a=0):
    (∀(ε:ℂ) α a,Ward.totalP (fullU d ε) (fullV d ε) α a=0) ∧
    Tendsto (fun ε:ℂ=>ε^3*physicalSoft d r q ε) (𝓝[≠] (0:ℂ))
      (𝓝 (softWeight d.u d.v d.s d.t d.x d.y*physicalHard d r q)):=by
  exact ⟨fun ε α a=>whole_soft_momentum _ _ _ _ _ _ d.LR ε P α a,actual_Hodges_soft d r q⟩

#print axioms actual_graviton_family
#print axioms unchanged_physical_prefactor
#print axioms actual_raw_soft_det_limit
#print axioms actual_Hodges_soft
end AdS5CFT4.Perturbative.HodgesSoft
