import AdS5CFT4.Localization.BaryonVertex
import AdS5CFT4.Localization.BaryonStringEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Exact existence threshold for the selected k-string baryon saddle
If k of the N tadpole-canceling strings connect to the boundary
and N−k run straight toward the Poincaré horizon, their actual
radial energy is ∫_Z^∞ dz/z²=1/Z per string. Together with the
independently derived wrapped D5 mass 1/4 this fixes the end
coefficient c=(5N/4−k)/k. Force balance has a regular real
solution iff k≥5N/8 (strict inequality for a positive radius).
This is existence of the specified symmetric classical necessary
force-balance solution; it is NOT the stronger fluctuation
stability bound or a quantum bound state proof.
Cf. hep-th/9806158.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BaryonReducedVertex
open BaryonStringShape BaryonStringEnergy BaryonVertex
theorem downEnergy {Z:ℝ}(P:0 < Z):(∫z in Ioi Z,1/z^2)=1/Z:=by
  have H:=integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) P
  rw [show (-2:ℝ)+1= -1 by norm_num] at H
  simp only [rpow_neg_one,rpow_neg (by positivity : 0≤Z),rpow_natCast] at H
  have E:(∫z in Ioi Z,1/z^2)=∫z in Ioi Z,z^(-2:ℝ):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z V;dsimp;rw [rpow_neg (P.trans V.out).le,rpow_two,one_div]
  rw [E,H,rpow_one];ring
def c(N k:ℝ):ℝ:=(5*N/4-k)/k
theorem c_pos {N k:ℝ}(N0:0 < N)(K0:0 < k)(K:k≤N):0 < c N k:=by unfold c;exact div_pos (by linarith) K0
theorem c_bound {N k:ℝ}(K0:0 < k):c N k≤1↔5*N/8≤k:=by
  unfold c;rw [div_le_iff₀ K0];constructor <;> intro H <;> linarith
theorem c_strict {N k:ℝ}(K0:0 < k):c N k < 1↔5*N/8 < k:=by
  unfold c;rw [div_lt_iff₀ K0];constructor <;> intro H <;> linarith
def force(γ:ℝ):ℝ:=1/sqrt (1+(slope γ 1)^2)
theorem force_bounds {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):0 < force γ ∧ force γ≤1:=by
  unfold force;rw [end_force G]
  have D:=den_pos G (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  change 0<1-γ^2*1^4 at D
  rw [one_pow,mul_one] at D
  exact ⟨sqrt_pos.2 D,sqrt_le_one.2 (by linarith [sq_nonneg γ])⟩
theorem has_saddle {N k:ℝ}(N0:0 < N)(K0:0 < k)(K:k≤N):
    (∃γ∈Ico (0:ℝ) 1,force γ=c N k)↔5*N/8≤k:=by
  constructor
  · rintro ⟨γ,G,E⟩
    apply (c_bound K0).1;rw [←E];exact (force_bounds G).2
  · intro H
    have C0:=c_pos N0 K0 K
    have C1: c N k≤1:=(c_bound K0).2 H
    have Q:0≤1-(c N k)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr C1) (show 0≤1+c N k by linarith)]
    let γ:=sqrt (1-(c N k)^2)
    have A:γ^2=1-(c N k)^2:=sq_sqrt Q
    have G:γ∈Ico (0:ℝ) 1:=⟨sqrt_nonneg _,by simpa [γ] using sqrt_lt_sqrt Q (show 1-(c N k)^2<1 by nlinarith [sq_pos_of_pos C0])⟩
    refine ⟨γ,G,?_⟩
    unfold force;rw [end_force G,A,sub_sub_cancel,sqrt_sq C0.le]
theorem has_positive {N k:ℝ}(N0:0 < N)(K0:0 < k)(K:k≤N):
    (∃γ∈Ioo (0:ℝ) 1,force γ=c N k)↔5*N/8 < k:=by
  constructor
  · rintro ⟨γ,G,E⟩
    apply (c_strict K0).1
    rw [←E];unfold force;rw [end_force ⟨G.1.le,G.2⟩]
    have D:=den_pos (show γ∈Ico (0:ℝ) 1 from ⟨G.1.le,G.2⟩) (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    have P:0≤1-γ^2:=by simpa [den] using D.le
    simpa using sqrt_lt_sqrt P (show 1-γ^2<1 by nlinarith [sq_pos_of_pos G.1])
  · intro H
    have C0:=c_pos N0 K0 K
    have C1:= (c_strict K0).2 H
    have Q:0 < 1-(c N k)^2:=by nlinarith [mul_pos (sub_pos.mpr C1) (show 0<1+c N k by linarith)]
    let γ:=sqrt (1-(c N k)^2)
    have A:γ^2=1-(c N k)^2:=sq_sqrt Q.le
    have G:γ∈Ioo (0:ℝ) 1:=⟨sqrt_pos.2 Q,by simpa [γ] using sqrt_lt_sqrt Q.le (show 1-(c N k)^2<1 by nlinarith [sq_pos_of_pos C0])⟩
    refine ⟨γ,G,?_⟩
    unfold force;rw [end_force ⟨G.1.le,G.2⟩,A,sub_sub_cancel,sqrt_sq C0.le]
theorem end_coefficient {N k:ℝ}(K0:0 < k):
    c N k=(N/4+(N-k))/k:=by unfold c;ring
def cut(N k γ e:ℝ):ℝ:=normalized γ e+(c N k-1/4)
theorem binding {N k γ:ℝ}(N0:0 < N)(K0:0 < k)(K:k≤N)(G:γ∈Ico (0:ℝ) 1)(B:force γ=c N k):
    Tendsto (cut N k γ) (𝓝[>] (0:ℝ)) (𝓝 (-(γ^2*(∫u in (0:ℝ)..1,kernel γ u)))):=by
  have H: sqrt (1-γ^2)=c N k:=by rw [←B];exact (end_force G).symm
  have E:1/4-sqrt (1-γ^2)-γ^2*(∫u in (0:ℝ)..1,kernel γ u)+(c N k-1/4)=
      -(γ^2*(∫u in (0:ℝ)..1,kernel γ u)):=by rw [H];ring
  have T:=(renormalized G).add_const (c N k-1/4)
  rw [E] at T
  exact T
#print axioms downEnergy
#print axioms has_saddle
#print axioms has_positive
#print axioms binding
end AdS5CFT4.Localization.BaryonReducedVertex
