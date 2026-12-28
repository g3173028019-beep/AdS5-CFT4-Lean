import AdS5CFT4.Moduli.D3ClusterCharges
import AdS5CFT4.Moduli.D3ClusterColour

/-! Finite stack splitting: combine actual matrix root counting, measured
10d flux and independently reduced round-throat gravity coefficients.
The original brane-position/string-scale normalization is exposed.
The leading Einstein anomaly difference matches the finite-rank free/R
anomaly functionals, including the diagonal U(1)'s. It is not a theorem of
quantum RG evolution or of the existence of all IR CFTs. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Matrix Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Gauge.Anomaly

def crossPairProduct {K:ℕ}(m:Fin K→ℕ):ℝ:=
    ∑i:Fin K,∑j:Fin K, if i < j then (m i:ℝ)*m j else 0

theorem colour_count_in_pairs {K:ℕ}(m:Fin K→ℕ):
    (Fintype.card (CrossBlock m):ℝ)=2*crossPairProduct m:=by
  let M (i:Fin K):ℝ:=m i
  have T:(rankTotal m:ℝ)^2=∑i:Fin K,∑j:Fin K,M i*M j:=by
    simp [rankTotal,M,pow_two,sum_mul,mul_sum,mul_comm]
  have E(i j:Fin K):M i*M j=(if i=j then M i^2 else 0)+
      ((if i < j then M i*M j else 0)+(if j < i then M j*M i else 0)):=by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · subst j;simp [pow_two]
    · simp [h,h.ne',not_lt_of_ge h.le,mul_comm]
  have S:
      (∑i:Fin K,∑j:Fin K,M i*M j)=
      (∑i:Fin K,M i^2)+2*crossPairProduct m:=by
    calc
      _ = ∑i:Fin K,∑j:Fin K,((if i=j then M i^2 else 0)+
          ((if i < j then M i*M j else 0)+(if j < i then M j*M i else 0))):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        exact E i j
      _ = _ := by
        simp_rw [sum_add_distrib]
        have D(i:Fin K):(∑j:Fin K,if i=j then M i^2 else 0)=M i^2:=by simp
        simp_rw [D]
        have Q:(∑i:Fin K,∑j:Fin K,if j < i then M j*M i else 0)=crossPairProduct m:=by
          rw [sum_comm];rfl
        rw [Q]
        change (∑i:Fin K,M i^2)+(crossPairProduct m+crossPairProduct m)=_
        ring
  have H:(Fintype.card (CrossBlock m):ℝ)+rankSquares m=(rankTotal m:ℝ)^2:=by
    exact_mod_cast actual_cross_card m
  rw [T,S] at H
  have D:(rankSquares m:ℝ)=∑i:Fin K,M i^2:=by simp [rankSquares,M]
  rw [D] at H
  linarith

theorem nontrivial_split_positive {K:ℕ}(m:Fin K→ℕ)(mp:∀i,0<m i)(i j:Fin K)(ne:i≠j):
    0<Fintype.card (CrossBlock m):=by
  let a:BlockColor m:=⟨i,⟨0,mp i⟩⟩
  let b:BlockColor m:=⟨j,⟨0,mp j⟩⟩
  letI:Nonempty (CrossBlock m):=⟨⟨(a,b),ne⟩⟩
  exact Fintype.card_pos

theorem branePosition_injective {α:ℝ}(ap:0<α):
    Function.Injective (branePosition α):=by
  intro a b E
  exact WithLp.toLp_injective 2 (smul_right_injective _ (stringScale_pos ap).ne' E)

/-- Root strings of the split configuration still evaluate the original
scalar Hessian eigenmass, not the length of a freely chosen flat
transverse metric. The actual full multi-centre metric enters the
worldsheet variational problem, including possible isolated source
contacts. -/
theorem each_cross_string {K:ℕ}(m:Fin K→ℕ)(mp:∀i,0<m i)
    {gs α:ℝ}(gp:0<gs)(ap:0<α)(h:ℝ)(hp:0≤h)
    (e:BlockColor m ≃ Fin (rankTotal m))(x:Positions (rankTotal m))
    (v:Fin K→RealSix)(sep:Function.Injective v)
    (sites:∀i a,x (e ⟨i,a⟩)=v i)(a b:BlockColor m)(ne:a.1≠b.1):
    IsLeast (staticStringEnergies α h (fun i=>branePosition α (v i))
      (fun i=>d3Charge gs α (m i)) (branePosition α (v a.1)) (branePosition α (v b.1)))
      (Real.sqrt (massSq (displacement x (e a) (e b)))):=by
  have E:branePosition α (v a.1)≠branePosition α (v b.1):=
    fun h=>ne (sep (branePosition_injective ap h))
  have L:=actual_static_minimum (Nat.zero_lt_of_lt a.1.isLt) ap hp
    (fun i=>branePosition α (v i)) (fun i=>d3Charge gs α (m i))
    (fun i=>d3Charge_positive gp ap (mp i)) E
  rw [←open_string_mass ap x (e a) (e b),sites a.1 a.2,sites b.1 b.2]
  exact L

def gravityAnomalyLoss {K:ℕ}(gs α G10:ℝ)(m:Fin K→ℕ):ℝ:=
    throatEinsteinA gs α G10 (rankTotal m)-∑i,throatEinsteinA gs α G10 (m i)

theorem gravity_colour_anomaly_loss {K:ℕ}{gs α G10:ℝ}(gp:0<gs)(ap:0<α)
    (Gpos:0<G10)(iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (m:Fin K→ℕ)(mp:∀i,0<m i)(j:Fin K):
    gravityAnomalyLoss gs α G10 m=(Fintype.card (CrossBlock m):ℝ)/4 ∧
    gravityAnomalyLoss gs α G10 m=crossPairProduct m/2 ∧
    gravityAnomalyLoss gs α G10 m=((freeA ((rankTotal m)^2)-
      freeA (Module.finrank ℂ (BlockMat m)) :ℚ):ℝ) ∧
    gravityAnomalyLoss gs α G10 m=((fromR_A (adjointDim (rankTotal m))-
      fromR_A (blockSpecialDim m) :ℚ):ℝ):=by
  have Np:0<rankTotal m:=(mp j).trans_le (single_le_sum (f:=m) (fun _ _=>Nat.zero_le _) (mem_univ j))
  have A:gravityAnomalyLoss gs α G10 m=(Fintype.card (CrossBlock m):ℝ)/4:=by
    unfold gravityAnomalyLoss
    rw [throatEinsteinA_eq gp ap Gpos iib Np]
    have H:(∑i:Fin K,throatEinsteinA gs α G10 (m i))=(rankSquares m:ℝ)/4:=by
      simp_rw [throatEinsteinA_eq gp ap Gpos iib (mp _)]
      simp [rankSquares,Nat.cast_sum,sum_div]
    rw [H]
    have E:(Fintype.card (CrossBlock m):ℝ)+rankSquares m=(rankTotal m:ℝ)^2:=by
      exact_mod_cast actual_cross_card m
    linarith
  have U:((freeA ((rankTotal m)^2)-freeA (Module.finrank ℂ (BlockMat m)):ℚ):ℝ)=
      (Fintype.card (CrossBlock m):ℝ)/4:=by rw [(exact_U_anomaly_loss m).1];push_cast;ring
  have SU:((fromR_A (adjointDim (rankTotal m))-fromR_A (blockSpecialDim m):ℚ):ℝ)=
      (Fintype.card (CrossBlock m):ℝ)/4:=by rw [(exact_SU_anomaly_loss m j (mp j)).1];push_cast;ring
  refine ⟨A,?_,A.trans U.symm,A.trans SU.symm⟩
  rw [A,colour_count_in_pairs]
  ring

theorem strict_geometry_anomaly_loss {K:ℕ}{gs α G10:ℝ}(gp:0<gs)(ap:0<α)
    (Gpos:0<G10)(iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (m:Fin K→ℕ)(mp:∀i,0<m i)(i j:Fin K)(ne:i≠j):
    0<gravityAnomalyLoss gs α G10 m:=by
  rw [(gravity_colour_anomaly_loss gp ap Gpos iib m mp i).1]
  exact div_pos (by exact_mod_cast nontrivial_split_positive m mp i j ne) (by norm_num)

#print axioms colour_count_in_pairs
#print axioms each_cross_string
#print axioms gravity_colour_anomaly_loss
#print axioms strict_geometry_anomaly_loss
end AdS5CFT4.Moduli.Multi
