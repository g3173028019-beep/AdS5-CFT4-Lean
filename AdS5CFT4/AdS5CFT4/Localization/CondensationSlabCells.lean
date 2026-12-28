import Mathlib
/-! # Literal relative cubical cell model of T³ × (I,∂I)
The standard one-cube periodic torus CW model has one cell per subset of
coordinate axes. The two oriented faces of every free coordinate axis
are identified to the same lower cell, so their actual incidence signs
cancel. Relative interval end faces are removed; the surviving cells
are torus cells times the open interval. This computes the finite
relative two-form gauging cochains and gauge-of-gauge volume.
Physical fusion input: Choi–Córdova–Hsin–Lam–Shao arXiv:2111.01139 §2.2
(2.17–19), not an assumption that the wall is invertible.
-/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
def cells(k:ℕ):Finset (Finset (Fin 3)):=(univ:Finset (Fin 3)).powersetCard k
abbrev Cell(k:ℕ):=↥(cells k)
theorem cell_card(k:ℕ):Fintype.card (Cell k)=Nat.choose 3 k:=by
  simp [cells,card_powersetCard]
def faceSign(S:Finset (Fin 3))(a:Fin 3):ℤ:=(-1)^(S.filter (fun b↦b<a)).card
def faceImage(S:Finset (Fin 3))(a:Fin 3)(_side:Bool):Finset (Fin 3):=S.erase a
def orientedBoundary(S T:Finset (Fin 3)):ℤ:=
    ∑a∈S,faceSign S a*((if faceImage S a true=T then 1 else 0)-
      (if faceImage S a false=T then 1 else 0))
theorem periodic_boundary_zero(S T:Finset (Fin 3)):orientedBoundary S T=0:=by
  unfold orientedBoundary
  apply sum_eq_zero;intro a _
  simp only [faceImage]
  split_ifs <;> simp_all
abbrev TorusCochain(N k:ℕ):=Cell k→ZMod N
def torusD(N k:ℕ)(f:TorusCochain N k):TorusCochain N (k+1):=
    fun s↦∑t:Cell k,(orientedBoundary s.val t.val:ZMod N)*f t
theorem torusD_zero(N k:ℕ)(f:TorusCochain N k):torusD N k f=0:=by
  ext s;simp [torusD,periodic_boundary_zero]
def RelCell:ℕ→Type
  | 0=>Empty
  | k+1=>Cell k
instance relFintype(k:ℕ):Fintype (RelCell k):=by
  cases k with
  | zero=>unfold RelCell;infer_instance
  | succ k=>unfold RelCell;infer_instance
instance relDecEq(k:ℕ):DecidableEq (RelCell k):=Classical.decEq _
def relativeBoundary(k:ℕ):RelCell (k+1)→RelCell k→ℤ:=
  match k with
  | 0=>fun _ t↦Empty.elim t
  | k+1=>fun s t↦orientedBoundary s.val t.val
theorem relative_boundary_zero(k:ℕ)(s:RelCell (k+1))(t:RelCell k):
    relativeBoundary k s t=0:=by
  cases k with
  | zero=>exact Empty.elim t
  | succ k=>exact periodic_boundary_zero _ _
abbrev RelCochain(N k:ℕ):=RelCell k→ZMod N
def relativeD(N k:ℕ)(f:RelCochain N k):RelCochain N (k+1):=
    fun s↦∑t:RelCell k,(relativeBoundary k s t:ZMod N)*f t
theorem relativeD_zero(N k:ℕ)(f:RelCochain N k):relativeD N k f=0:=by
  ext s;simp [relativeD,relative_boundary_zero]
theorem relative_complex(N k:ℕ)(f:RelCochain N k):relativeD N (k+1) (relativeD N k f)=0:=
  relativeD_zero _ _ _
variable {N:ℕ} [NeZero N]
theorem rel_cochain_card(k:ℕ):Fintype.card (RelCochain N (k+1))=N^(Nat.choose 3 k):=by
  rw [Fintype.card_pi]
  simp only [ZMod.card,Finset.prod_const,Finset.card_univ]
  change N^(Fintype.card (Cell k))=N^(Nat.choose 3 k)
  rw [cell_card]
theorem rel0_card:Fintype.card (RelCochain N 0)=1:=by simp [RelCell,Fintype.card_pi]
theorem rel1_card:Fintype.card (RelCochain N 1)=N:=by simpa using (rel_cochain_card (N:=N) 0)
theorem rel2_card:Fintype.card (RelCochain N 2)=N^3:=by rw [rel_cochain_card (N:=N) 1];norm_num
theorem rel3_card:Fintype.card (RelCochain N 3)=N^3:=by rw [rel_cochain_card (N:=N) 2];norm_num
def flat(B:RelCochain N 2):Prop:=relativeD N 2 B=0
theorem all_flat(B:RelCochain N 2):flat B:=relativeD_zero _ _ _
def oneGauge(lambdaGauge:RelCochain N 1)(B:RelCochain N 2):RelCochain N 2:=B+relativeD N 1 lambdaGauge
theorem gauge_stationary(lambdaGauge:RelCochain N 1)(B:RelCochain N 2):oneGauge lambdaGauge B=B:=by
  rw [oneGauge,relativeD_zero,add_zero]
/-- The gauge equivalence relation, after taking the relative boundary
condition, is genuinely equality here; every stabilizer has size N. -/
theorem same_orbit_iff(B C:RelCochain N 2):
    (∃lambdaGauge:RelCochain N 1,oneGauge lambdaGauge B=C)↔B=C:=by
  constructor
  · rintro ⟨lambdaGauge,H⟩;simpa [gauge_stationary] using H
  · rintro rfl;exact ⟨0,gauge_stationary _ _⟩
def flatSet:Finset (RelCochain N 2):=by classical exact univ.filter flat
theorem flatSet_full:(flatSet (N:=N))=univ:=by
  ext B;simp [flatSet,all_flat]
def slabVolume(N:ℕ)[NeZero N]:ℂ:=
    (Fintype.card (RelCochain N 0):ℂ)/(Fintype.card (RelCochain N 1):ℂ)
theorem slab_volume_actual:slabVolume N=1/(N:ℂ):=by rw [slabVolume,rel0_card,rel1_card];simp
def slabAmplitude(f:RelCochain N 2→ℂ):ℂ:=
    slabVolume N *∑B∈flatSet,f B
theorem actual_slab_sum(f:RelCochain N 2→ℂ):slabAmplitude f=1/(N:ℂ)*∑B,f B:=by
  rw [slabAmplitude,flatSet_full,slab_volume_actual]
theorem trivial_slab_amplitude:slabAmplitude (N:=N) (fun _↦1)=(N:ℂ)^2:=by
  rw [actual_slab_sum,Finset.sum_const,Finset.card_univ,rel2_card]
  simp
  have H:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  field_simp [H] <;> ring
#print axioms periodic_boundary_zero
#print axioms actual_slab_sum
#print axioms trivial_slab_amplitude
end AdS5CFT4.Localization.CondensationSlab
