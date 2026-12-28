import AdS5CFT4.Moduli.SpecialStabilizer
import AdS5CFT4.Moduli.RootSpectrum
import AdS5CFT4.Gauge.AnomalyLedger
import Mathlib.Data.Fintype.BigOperators

/-! Independent finite-colour side of the separated D3 cluster dictionary.
The unbroken group is established by actual joint scalar positions in
SpecialStabilizer; here we count the complexified Lie algebra and the
cross-block massive root directions, including arbitrary multiplicities.
The N=4 free Weyl anomaly coefficients (and their physical protection)
are distinct inputs from classical geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Matrix
open scoped BigOperators

abbrev BlockColor {K:ℕ}(m:Fin K→ℕ) := Σi:Fin K,Fin (m i)
abbrev BlockMat {K:ℕ}(m:Fin K→ℕ) := ∀i:Fin K,Matrix (Fin (m i)) (Fin (m i)) ℂ
def rankTotal {K:ℕ}(m:Fin K→ℕ):ℕ:=∑i,m i
def rankSquares {K:ℕ}(m:Fin K→ℕ):ℕ:=∑i,(m i)^2
abbrev SameBlock {K:ℕ}(m:Fin K→ℕ) := {p:BlockColor m × BlockColor m // p.1.1=p.2.1}
abbrev CrossBlock {K:ℕ}(m:Fin K→ℕ) := {p:BlockColor m × BlockColor m // p.1.1≠p.2.1}

def sameBlockEquiv {K:ℕ}(m:Fin K→ℕ):
    (Σi:Fin K,Fin (m i)×Fin (m i)) ≃ SameBlock m where
  toFun x:=⟨(⟨x.1,x.2.1⟩,⟨x.1,x.2.2⟩),rfl⟩
  invFun x:=match x with
    | ⟨(⟨i,a⟩,⟨j,b⟩),h⟩=>⟨i,a,cast (congrArg (fun i=>Fin (m i)) h.symm) b⟩
  left_inv := by rintro ⟨i,a,b⟩;rfl
  right_inv := by rintro ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,h⟩;dsimp at h;subst j;rfl

theorem actual_same_card {K:ℕ}(m:Fin K→ℕ):
    Fintype.card (SameBlock m)=rankSquares m:=by
  rw [←Fintype.card_congr (sameBlockEquiv m)]
  simp [rankSquares,pow_two]

theorem actual_cross_card {K:ℕ}(m:Fin K→ℕ):
    Fintype.card (CrossBlock m)+rankSquares m=(rankTotal m)^2:=by
  have E:=Fintype.card_subtype_compl (fun p:BlockColor m×BlockColor m=>p.1.1=p.2.1)
  change Fintype.card (CrossBlock m)=Fintype.card (BlockColor m×BlockColor m)-Fintype.card (SameBlock m) at E
  rw [Fintype.card_prod,Fintype.card_sigma,←pow_two,actual_same_card] at E
  simp only [Fintype.card_fin] at E
  have H:=Fintype.card_le_of_injective (f:=fun p:SameBlock m=>p.val) Subtype.val_injective
  rw [actual_same_card,Fintype.card_prod,Fintype.card_sigma,←pow_two] at H
  simp only [Fintype.card_fin] at H
  unfold rankTotal
  omega

/-- The true conjugation block product was proved for the original
scalar matrices. This lemma identifies the root colour pairs by the
original physical squared mass operator, including collision sectors. -/
theorem actual_root_mass_block {K:ℕ}(m:Fin K→ℕ)
    (e:BlockColor m ≃ Fin (rankTotal m))(x:Positions (rankTotal m))
    (v:Fin K→RealSix)(sep:Function.Injective v)
    (sites:∀i a,x (e ⟨i,a⟩)=v i)(a b:BlockColor m):
    massSq (x (e a)-x (e b))=0 ↔ a.1=b.1:=by
  rw [sites a.1 a.2,sites b.1 b.2]
  constructor
  · intro E
    by_contra ne
    exact (massSq_ne_of_nonzero (sub_ne_zero.mpr fun h=>ne (sep h))) E
  · intro E
    simp [E,massSq]

theorem actual_block_rank {K:ℕ}(m:Fin K→ℕ):
    Module.finrank ℂ (BlockMat m)=rankSquares m:=by
  simp [BlockMat,Module.finrank_pi_fintype,Module.finrank_matrix,rankSquares,pow_two]

/-- The total trace restriction is a single linear constraint, not
one traceless constraint per stack. -/
def blockTotalTrace {K:ℕ}(m:Fin K→ℕ):BlockMat m →ₗ[ℂ] ℂ:=
    ∑i,(Matrix.traceLinearMap (Fin (m i)) ℂ ℂ).comp (LinearMap.proj i)

theorem block_total_trace_apply {K:ℕ}(m:Fin K→ℕ)(B:BlockMat m):
    blockTotalTrace m B=∑i, (B i).trace:=by
  simp [blockTotalTrace]

theorem actual_block_trace_surj {K:ℕ}(m:Fin K→ℕ)(j:Fin K)(jp:0<m j):
    Function.Surjective (blockTotalTrace m):=by
  classical
  intro c
  let n:Fin (m j):=⟨0,jp⟩
  let B:BlockMat m:=Function.update (fun _=>0) j (Matrix.single n n c)
  refine ⟨B,?_⟩
  rw [block_total_trace_apply]
  rw [sum_eq_single j]
  · simp [B,Matrix.trace_single_eq_same]
  · intro i _ ne
    simp [B,Function.update_of_ne ne]
  · simp

def blockSpecialDim {K:ℕ}(m:Fin K→ℕ):ℕ:=
    Module.finrank ℂ (LinearMap.ker (blockTotalTrace m))

theorem actual_block_special_rank {K:ℕ}(m:Fin K→ℕ)(j:Fin K)(jp:0<m j):
    blockSpecialDim m+1=rankSquares m:=by
  have h:Function.Surjective (blockTotalTrace m):=actual_block_trace_surj m j jp
  have f:=(blockTotalTrace m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_self,actual_block_rank] at f
  simpa [blockSpecialDim,add_comm] using f

open AdS5CFT4.Gauge.Anomaly

theorem exact_U_anomaly_loss {K:ℕ}(m:Fin K→ℕ):
    freeA ((rankTotal m)^2)-freeA (Module.finrank ℂ (BlockMat m))=
      (Fintype.card (CrossBlock m):ℚ)/4 ∧
    freeC ((rankTotal m)^2)-freeC (Module.finrank ℂ (BlockMat m))=
      (Fintype.card (CrossBlock m):ℚ)/4:=by
  rw [actual_block_rank,(free_count _).1,(free_count _).1,(free_count _).2,(free_count _).2]
  have E:(Fintype.card (CrossBlock m):ℚ)+rankSquares m=(↑((rankTotal m)^2):ℚ):=by
    exact_mod_cast actual_cross_card m
  constructor <;> linarith

theorem exact_SU_anomaly_loss {K:ℕ}(m:Fin K→ℕ)(j:Fin K)(jp:0<m j):
    fromR_A (adjointDim (rankTotal m))-fromR_A (blockSpecialDim m)=
      (Fintype.card (CrossBlock m):ℚ)/4 ∧
    fromR_C (adjointDim (rankTotal m))-fromR_C (blockSpecialDim m)=
      (Fintype.card (CrossBlock m):ℚ)/4:=by
  have Np:0<rankTotal m:=jp.trans_le (single_le_sum (f:=m) (fun _ _=>Nat.zero_le _) (mem_univ j))
  have U:(adjointDim (rankTotal m):ℚ)+1=(↑((rankTotal m)^2):ℚ):=by
    exact_mod_cast actual_adjoint_rank (rankTotal m) Np
  have D:(blockSpecialDim m:ℚ)+1=rankSquares m:=by exact_mod_cast actual_block_special_rank m j jp
  have E:(Fintype.card (CrossBlock m):ℚ)+rankSquares m=(↑((rankTotal m)^2):ℚ):=by
    exact_mod_cast actual_cross_card m
  simp only [(r_current_matches_free _).1,(r_current_matches_free _).2,(free_count _).1,(free_count _).2]
  constructor <;> linarith

#print axioms actual_cross_card
#print axioms actual_root_mass_block
#print axioms actual_block_special_rank
#print axioms exact_U_anomaly_loss
#print axioms exact_SU_anomaly_loss
end AdS5CFT4.Moduli.Multi
