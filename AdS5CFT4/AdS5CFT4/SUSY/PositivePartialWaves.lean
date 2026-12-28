import AdS5CFT4.SUSY.OrderedGaussSeries
import AdS5CFT4.SUSY.LongAtomic2222

/-! # Strict positivity of real unitary 4d equal-external conformal waves
The separated ordered OPE sheet 0<y<x<1 admits a uniform elementary
lower bound. Importantly the Gauss determinant is not replaced by a
product of positive entries: its ordered minors have been proved positive. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222 Filter Finset
open scoped Topology

def realWave (H L x y:ℝ) := x*y/(x-y)*
  ((x^H*series H x)*(y^L*series L y)-(x^L*series L x)*(y^H*series H y))
def spinPoly (k:ℕ) (x y:ℝ) := ∑ i ∈ range (k+1),x^i*y^(k-i)
def floorWave (k:ℕ) (L x y:ℝ) := x*y*x^L*y^L*spinPoly k x y

theorem spin_pos (k:ℕ) {x y:ℝ} (x0:0<x) (y0:0<y) : 0<spinPoly k x y :=
  sum_pos (fun i _ ↦ mul_pos (pow_pos x0 i) (pow_pos y0 _)) (nonempty_range_iff.mpr (by omega))

theorem floor_pos (k:ℕ) (L:ℝ) {x y:ℝ} (x0:0<x) (y0:0<y) : 0<floorWave k L x y := by
  have p:=spin_pos k x0 y0; unfold floorWave; positivity

theorem bare_le_det {L H x y:ℝ} (L0:0<L) (lh:L≤H) (y0:0<y) (yx:y<x) (x1:x<1) :
    x^H*y^L-y^H*x^L ≤ (x^H*series H x)*(y^L*series L y)-(x^L*series L x)*(y^H*series H y) := by
  have x0:=y0.trans yx; have y1:=yx.trans x1; have H0:=L0.trans_le lh
  have m:=series_minor L0 lh y0.le yx.le x1
  set A:=x^H*y^L; set B:=y^H*x^L
  set P:=series H x*series L y; set Q:=series H y*series L x
  have BA:B≤A := by
    have e : H=L+(H-L) := by ring
    unfold A B; nth_rw 1 [e]; nth_rw 2 [e]
    rw [Real.rpow_add y0,Real.rpow_add x0]
    have p:=Real.rpow_le_rpow y0.le yx.le (sub_nonneg.mpr lh)
    convert mul_le_mul_of_nonneg_right p (mul_nonneg (Real.rpow_nonneg y0.le L) (Real.rpow_nonneg x0.le L)) using 1 <;> ring
  have q:1≤Q:=one_le_mul_of_one_le_of_one_le (one_le_series H0 y0.le y1) (one_le_series L0 x0.le x1)
  have a:0≤A:=mul_nonneg (Real.rpow_nonneg x0.le H) (Real.rpow_nonneg y0.le L)
  have p : 0≤A*(P-Q) := mul_nonneg a (sub_nonneg.mpr m)
  have r : 0≤(A-B)*(Q-1) := mul_nonneg (sub_nonneg.mpr BA) (sub_nonneg.mpr q)
  calc
    A-B ≤ A*P-B*Q := by linarith only [show 0≤ A*P-B*Q-(A-B) by linear_combination p+r]
    _=_ := by unfold A P B Q; ring

theorem floor_le_realWave {L H x y:ℝ} {k:ℕ} (L0:0<L) (gap:H=L+(k+1:ℕ)) (y0:0<y)
    (yx:y<x) (x1:x<1) : floorWave k L x y ≤ realWave H L x y := by
  have x0:=y0.trans yx
  have lh:L≤H := by rw [gap]; exact le_add_of_nonneg_right (by positivity)
  have e1 : x^H=x^L*x^(k+1) := by rw [gap,Real.rpow_add x0,Real.rpow_natCast]
  have e2 : y^H=y^L*y^(k+1) := by rw [gap,Real.rpow_add y0,Real.rpow_natCast]
  have e3 : spinPoly k x y*(x-y)=x^(k+1)-y^(k+1) := by simpa [spinPoly] using geom_sum₂_mul x y (k+1)
  unfold realWave
  calc
    _=x*y/(x-y)*(x^H*y^L-y^H*x^L) := by
      rw [e1,e2]; unfold floorWave
      calc
        _=x*y/(x-y)*(x^L*y^L*(spinPoly k x y*(x-y))) := by
          field_simp [sub_ne_zero.mpr yx.ne']
        _=_ := by rw [e3]; ring
    _≤_ := mul_le_mul_of_nonneg_left (bare_le_det L0 lh y0 yx x1) (by positivity)

theorem complex_wave {H L x y:ℝ} (H0:0<H) (L0:0<L) (x0:0≤x) (y0:0≤y) (x1:x<1) (y1:y<1) :
    (realWave H L x y:ℂ)=block (seed 0 0 H) (seed 0 0 L) x y := by
  unfold realWave block alternating pref
  rw [← real_seed H0 x0 x1,← real_seed H0 y0 y1,← real_seed L0 x0 x1,← real_seed L0 y0 y1]
  push_cast; ring

/-- It is the actual 2222 long atomic wave, not a separately declared
positive spectral kernel. The statement does not apply to its difference
with the crossed channel, whose sign is not automatic. -/
theorem atomic_positive {d x y:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (y0:0<y) (yx:y<x) (x1:x<1) :
    0<(atomic d ℓ x y).re ∧ (atomic d ℓ x y).im=0 := by
  let H:ℝ:=(d+4+ℓ)/2; let L:ℝ:=(d+4-ℓ-2)/2
  have L0:0<L := by dsimp [L]; linarith
  have gap:H=L+(ℓ+1:ℕ) := by dsimp [H,L];push_cast;ring
  have H0:0<H := by rw [gap]; positivity
  have x0:=y0.trans yx; have y1:=yx.trans x1
  have pos:0<realWave H L x y := (floor_pos ℓ L x0 y0).trans_le (floor_le_realWave L0 gap y0 yx x1)
  have real_id:((realWave H L x y/(x*y)^2:ℝ):ℂ)=atomic d ℓ x y := by
    rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,complex_wave H0 L0 x0.le y0.le x1 y1]
    unfold atomic dolanOsborn
    have hi:(H:ℂ)=high ((d:ℂ)+4) ℓ := by unfold H high;push_cast;ring
    have lo:(L:ℂ)=low ((d:ℂ)+4) ℓ := by unfold L low;push_cast;ring
    rw [hi,lo]
  rw [← real_id]; exact ⟨div_pos pos (by positivity),rfl⟩

#print axioms floor_le_realWave
#print axioms atomic_positive
end AdS5CFT4.SUSY.PositiveBlock
