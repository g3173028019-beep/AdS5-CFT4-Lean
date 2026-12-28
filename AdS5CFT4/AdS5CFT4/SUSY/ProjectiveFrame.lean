import AdS5CFT4.SUSY.ConformalBulk

/-! # Seven real boundary rays detect the projective kernel
Six explicit Minkowski points give a six-vector basis after homogeneous
boundary embedding. A seventh boundary point has nonzero coordinates in
every basis direction. Thus any linear map fixing all seven rays is a scalar,
without assumptions about connectedness, density or global conformal classification. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open AdS5CFT4.SUSY.Conformal
abbrev SixCoeffs := Fin 6→ℝ

def corners : Fin 6→Vec :=
  ![![0,0,0,0],![1,0,0,0],![-1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]
def corner (i : Fin 6) : Ambient := boundary (corners i)
def synth (a : SixCoeffs) : Ambient := ∑ i, a i • corner i
private def s3 (X : Ambient) : ℝ := X.2.1 1+X.2.1 2+X.2.1 3
def readFrame (X : Ambient) : SixCoeffs :=
  ![X.1-2*s3 X+X.2.2,(s3 X-X.2.2+X.2.1 0)/2,(s3 X-X.2.2-X.2.1 0)/2,
    X.2.1 1,X.2.1 2,X.2.1 3]

theorem read_synth (a : SixCoeffs) : readFrame (synth a)=a := by
  funext i; fin_cases i <;>
    simp [readFrame,synth,s3,corner,corners,boundary,dot,Fin.sum_univ_succ,smul_eq_mul] <;> ring

theorem synth_read (X : Ambient) : synth (readFrame X)=X := by
  apply Prod.ext
  · simp [readFrame,synth,s3,corner,corners,boundary,Fin.sum_univ_succ,smul_eq_mul]; ring
  apply Prod.ext
  · funext i; fin_cases i <;> simp [readFrame,synth,s3,corner,corners,boundary,Fin.sum_univ_succ,smul_eq_mul] <;> ring
  · simp [readFrame,synth,s3,corner,corners,boundary,dot,Fin.sum_univ_succ,smul_eq_mul]; ring

private theorem injective_synth : Function.Injective synth :=
  (show Function.LeftInverse readFrame synth from read_synth).injective

def seventh : Vec := ![2,1,1,1]
def coords7 : SixCoeffs := ![-6,3,1,1,1,1]
theorem seventh_all_nonzero (i : Fin 6) : coords7 i≠0 := by fin_cases i <;> norm_num [coords7]
theorem seventh_expansion : synth coords7=boundary seventh := by
  rw [← synth_read (boundary seventh)]
  congr 1
  funext i; fin_cases i <;> norm_num [readFrame,s3,coords7,seventh,boundary,dot]

theorem seven_rays_scalar (L : Ambient →ₗ[ℝ] Ambient)
    (hc : ∀ i : Fin 6, sameRay (corner i) (L (corner i)))
    (hs : sameRay (boundary seventh) (L (boundary seventh))) :
    ∃ c : ℝ, c≠0 ∧ ∀ X, L X=c • X := by
  choose k hk hL using hc
  obtain ⟨c,hc,hs⟩:=hs
  have synth_map (a : SixCoeffs) : L (synth a)=synth (fun i ↦ a i*k i) := by
    simp [synth,map_sum,map_smul,hL,smul_smul]
  have synth_scale (c : ℝ) (a : SixCoeffs) : c • synth a=synth (fun i ↦ c*a i) := by
    simp [synth,Finset.smul_sum,smul_smul]
  rw [← seventh_expansion,synth_map,synth_scale] at hs
  have eqk (i : Fin 6) : k i=c := by
    have e:= congrFun (injective_synth hs) i
    change coords7 i*k i=c*coords7 i at e
    rw [mul_comm c (coords7 i)] at e
    exact mul_left_cancel₀ (seventh_all_nonzero i) e
  refine ⟨c,hc,fun X ↦ ?_⟩
  rw [← synth_read X,synth_map,synth_scale]
  apply congrArg synth; funext i; rw [eqk,mul_comm]

theorem rays_force_sign {A : Scalar.FourByFour} (ha : Special22 A)
    (fix : ∀x : Vec, sameRay (boundary x) (bulk A (boundary x))) :
    (∀X,bulk A X=X) ∨ (∀X,bulk A X= -X) := by
  obtain ⟨c,hc,h⟩:=seven_rays_scalar (bulk A) (fun i ↦ fix (corners i)) (fix seventh)
  have formc := spin_bulk_isometry ha ((1,(0:Vec),1):Ambient)
  rw [h] at formc
  simp [form,dot,smul_eq_mul] at formc
  have f : c*c=1 := by nlinarith
  rcases mul_self_eq_one_iff.mp f with e|e
  · left; intro X; rw [h,e,one_smul]
  · right; intro X; rw [h,e,neg_one_smul]

#print axioms seven_rays_scalar
#print axioms rays_force_sign
end AdS5CFT4.SUSY.ProjectiveSix
