import AdS5CFT4.Localization.CondensationTorusFusion
/-! # Untwisted 3d Z_N gauge theory coefficient and spherical normalization
The fusion coefficient is an actual 3d topological partition value.
For T³ the original one-form gauge field has one label per loop edge
and flatness is automatic in the periodic cell model; dividing by
the actual one-vertex gauge volume yields N², exactly the coefficient
of C². For S³, the usual CW model with a point and 3-cell has no
relative degree-two cells in its slab, giving quantum dimension
1/√N in the physical vacuum normalization of arXiv:2111.01139 §2.2.
-/
open Finset Real Complex
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
variable {N:ℕ} [NeZero N]
def torusGaugeFlat:Finset (TorusCochain N 1):=by classical exact univ.filter (fun a↦torusD N 1 a=0)
theorem torus_all_flat:(torusGaugeFlat (N:=N))=univ:=by
  ext a;simp [torusGaugeFlat,torusD_zero]
theorem actual_gauge_card(k:ℕ):Fintype.card (TorusCochain N k)=N^(Nat.choose 3 k):=by
  rw [Fintype.card_pi]
  simp only [ZMod.card,Finset.prod_const,Finset.card_univ]
  rw [cell_card]
def gaugePartition:ℂ:=(torusGaugeFlat (N:=N)).card/(Fintype.card (TorusCochain N 0):ℂ)
theorem gauge_partition_actual:gaugePartition (N:=N)=(N:ℂ)^2:=by
  rw [gaugePartition,torus_all_flat,card_univ,actual_gauge_card,actual_gauge_card]
  norm_num
  have NZ:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  field_simp [NZ] <;> ring
theorem actual_fusion_TQFT(ψ:State N):condense (condense ψ)=gaugePartition (N:=N)•condense ψ:=by
  rw [gauge_partition_actual,fusion_twice]
-- The point and 3-cell of S³ have no adjacent surviving boundary.
def SphereCell(k:ℕ):Type:=if k=0∨k=3 then Unit else Empty
instance sphereFintype(k:ℕ):Fintype (SphereCell k):=by
  unfold SphereCell
  split_ifs <;> infer_instance
instance sphereDecEq(k:ℕ):DecidableEq (SphereCell k):=Classical.decEq _
def SphereRelCell:ℕ→Type
  | 0=>Empty
  | k+1=>SphereCell k
instance sphereRelFintype(k:ℕ):Fintype (SphereRelCell k):=by cases k <;> unfold SphereRelCell <;> infer_instance
instance sphereRelDecEq(k:ℕ):DecidableEq (SphereRelCell k):=Classical.decEq _
abbrev SphereCoch(N k:ℕ):=SphereRelCell k→ZMod N
def sphereSlabNorm(N:ℕ)[NeZero N]:ℝ:=
    Fintype.card (SphereCoch N 0)*(Fintype.card (SphereCoch N 2):ℝ)/Fintype.card (SphereCoch N 1)
theorem sphere_slab_actual:sphereSlabNorm N=1/(N:ℝ):=by
  unfold sphereSlabNorm
  have A:Fintype.card (SphereCoch N 0)=1:=by simp [Fintype.card_pi,SphereRelCell]
  have B:Fintype.card (SphereCoch N 1)=N:=by simp [Fintype.card_pi,SphereRelCell,SphereCell]
  have C:Fintype.card (SphereCoch N 2)=1:=by simp [Fintype.card_pi,SphereRelCell,SphereCell]
  rw [A,B,C];simp
def sphereQuantumDimension(N:ℕ)[NeZero N]:ℝ:=Real.sqrt (sphereSlabNorm N)
theorem sphere_dimension_actual:sphereQuantumDimension N=1/Real.sqrt (N:ℝ):=by
  rw [sphereQuantumDimension,sphere_slab_actual,Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
#print axioms gauge_partition_actual
#print axioms actual_fusion_TQFT
#print axioms sphere_dimension_actual
end AdS5CFT4.Localization.CondensationSlab
