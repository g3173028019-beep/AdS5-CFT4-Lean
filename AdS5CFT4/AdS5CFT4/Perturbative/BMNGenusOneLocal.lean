import AdS5CFT4.Perturbative.BMNGenusOneCotangent

/-! # Uniform real-mode denominator control off the daughter resonances

Construct an explicit floor-based interval around each positive
noninteger b. Every integer resonance stays a uniformly positive
distance away. This gives a uniform |term(y,m)| ≤4|term(b,m)| for
all modes, allowing rigorous differentiation of their infinite sums.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology

def radius (b : ℝ) :=
  min b (min (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))/4

def localInterval (b : ℝ) := Ioo (b-radius b) (b+radius b)

theorem radius_positive {b : ℝ} (h : Regular b) : 0<radius b := by
  have A: (⌊b⌋:ℤ)<b := lt_of_le_of_ne (Int.floor_le b) (h.2 _).symm
  have B:=Int.lt_floor_add_one b
  unfold radius
  exact div_pos (lt_min h.1 (lt_min (sub_pos.mpr A) (sub_pos.mpr B))) (by norm_num)

theorem radius_le_center (b : ℝ) : 4*radius b≤b := by
  unfold radius
  linarith [min_le_left b (min (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))]

theorem separation (b : ℝ) (k : ℤ) : 4*radius b≤|b-(k:ℝ)| := by
  have L: 4*radius b≤b-(⌊b⌋:ℤ) := by
    unfold radius
    linarith [(min_le_right b (min (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))).trans
      (min_le_left (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))]
  have R: 4*radius b≤(⌊b⌋:ℤ)+1-b := by
    unfold radius
    linarith [(min_le_right b (min (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))).trans
      (min_le_right (b-(⌊b⌋:ℤ)) ((⌊b⌋:ℤ)+1-b))]
  by_cases K:k≤⌊b⌋
  · have V : (k:ℝ)≤(⌊b⌋:ℤ) := by exact_mod_cast K
    rw [abs_of_nonneg (by linarith [Int.floor_le b])]
    linarith
  · have V : ((⌊b⌋:ℤ):ℝ)+1≤(k:ℝ) := by exact_mod_cast (show ⌊b⌋+1≤k by omega)
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one b])]
    linarith

theorem center_mem {b : ℝ} (h : Regular b) : b∈localInterval b := by
  have R:=radius_positive h
  constructor <;>linarith

theorem local_distance {b y : ℝ} (hy : y∈localInterval b) : |y-b| <radius b := by
  exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem local_regular {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) :
    Regular y := by
  have R:=radius_positive h
  have B:=radius_le_center b
  refine ⟨by linarith [hy.1,h.1],?_⟩
  intro k E
  have S:=separation b k
  have D:=local_distance hy
  rw [E,abs_sub_comm] at D
  linarith

theorem local_abs_le {b y : ℝ} (hy : y∈localInterval b) : |y| ≤|b| +radius b := by
  calc
    |y| =|(y-b)+b| := by congr 1;ring
    _≤|y-b| +|b| := abs_add_le _ _
    _≤_ := by linarith [local_distance hy]

theorem local_dist_lower {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) (k : ℤ) :
    |b-(k:ℝ)| /2≤|y-(k:ℝ)| := by
  have S:=separation b k
  have D:=local_distance hy
  have T : |b-(k:ℝ)| ≤|b-y| +|y-(k:ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (b-y) (y-(k:ℝ))
  rw [abs_sub_comm b y] at T
  linarith [radius_positive h]

theorem local_den_lower {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) (m : ℕ) :
    |den b m| /4≤|den y m| := by
  have A := local_dist_lower h hy ((m:ℤ)+1)
  have B := local_dist_lower h hy (-((m:ℤ)+1))
  push_cast at A B
  rw [sub_neg_eq_add,sub_neg_eq_add] at B
  have C:=mul_le_mul B A (by positivity : 0≤|b-((m:ℝ)+1)| /2) (abs_nonneg _)
  unfold den
  rw [sq_sub_sq,sq_sub_sq,abs_mul,abs_mul,abs_sub_comm (((m:ℝ)+1)) b,
    abs_sub_comm (((m:ℝ)+1)) y]
  rw [add_comm ((m:ℝ)+1) b,add_comm ((m:ℝ)+1) y]
  nlinarith

theorem local_term_bound {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) (m : ℕ) :
    |term y m| ≤4*|term b m| := by
  have A:=local_den_lower h hy m
  have P : 0 < |den b m| := abs_pos.mpr (den_ne h m)
  unfold term
  rw [abs_inv,abs_inv]
  have Q : 0 < |den y m| := abs_pos.mpr (den_ne (local_regular h hy) m)
  calc
    _ ≤ (|den b m| /4)⁻¹ := (inv_le_inv₀ Q (by positivity)).mpr A
    _ = _ := by ring

#print axioms local_regular
#print axioms local_term_bound
end AdS5CFT4.Perturbative.BMNGenusOne
