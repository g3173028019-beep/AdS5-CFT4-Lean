import AdS5CFT4.Protected.GlobalKKHKLLFourier
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real MeasureTheory Finset
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi cosineIntegral cosine_zero)
open scoped Interval

def gapFreq(k n:ℕ):ℝ:=(k:ℝ)+2+2*(n:ℝ)
def bandRow(k n:ℕ):ℝ:=∫t in lo..hi,cos t^k*cos (gapFreq k n*t)
lemma band_int(k n:ℕ):IntervalIntegrable (fun t=>cos t^k*cos (gapFreq k n*t)) volume lo hi:=by
 apply Continuous.intervalIntegrable;fun_prop
lemma band_zero_base(n:ℕ):bandRow 0 n=0:=by
 have E:bandRow 0 n=cosineIntegral (n+1):=by
  unfold bandRow cosineIntegral
  apply intervalIntegral.integral_congr;intro t _
  rw [show gapFreq 0 n=2*((n+1:ℕ):ℝ) by unfold gapFreq;push_cast;ring];simp
 rw [E,cosine_zero _ (by omega)]
lemma band_rec(k n:ℕ):bandRow (k+1) n=(bandRow k n+bandRow k (n+1))/2:=by
 have E:(fun t=>cos t^(k+1)*cos (gapFreq (k+1) n*t))=fun t=>(cos t^k*cos (gapFreq k n*t)+cos t^k*cos (gapFreq k (n+1)*t))/2:=by
  funext t
  have A:gapFreq (k+1) n*t-t=gapFreq k n*t:=by unfold gapFreq;push_cast;ring
  have B:gapFreq (k+1) n*t+t=gapFreq k (n+1)*t:=by unfold gapFreq;push_cast;ring
  rw [pow_succ,←A,←B,cos_sub,cos_add];ring
 unfold bandRow
 rw [E,intervalIntegral.integral_div,intervalIntegral.integral_add (band_int k n) (band_int k (n+1))]
theorem actual_band_null(k n:ℕ):bandRow k n=0:=by
 induction k generalizing n with
 | zero=>exact band_zero_base n
 | succ k ih=>rw [band_rec,ih n,ih (n+1),add_zero,zero_div]
def longFreq(k l n:ℕ):ℝ:=(k:ℝ)+4+(l:ℝ)+2*(n:ℝ)
def lowFreq(l j:ℕ):ℝ:=(l:ℝ)+2*(j:ℝ)
/-- All integer KK normal modes have frequency beyond the true angular projection band. -/
theorem actual_low_cos_null(k l n j:ℕ)(hj:j≤1):
 (∫t in lo..hi,cos t^k*cos (lowFreq l j*t)*cos (longFreq k l n*t))=0:=by
 have E:(fun t=>cos t^k*cos (lowFreq l j*t)*cos (longFreq k l n*t))=
   fun t=>(cos t^k*cos (gapFreq k (n+1-j)*t)+cos t^k*cos (gapFreq k (n+l+j+1)*t))/2:=by
  funext t
  have A:longFreq k l n*t-lowFreq l j*t=gapFreq k (n+1-j)*t:=by
   unfold longFreq lowFreq gapFreq
   rw [Nat.cast_sub (by omega:j≤n+1)];push_cast;ring
  have B:longFreq k l n*t+lowFreq l j*t=gapFreq k (n+l+j+1)*t:=by unfold longFreq lowFreq gapFreq;push_cast;ring
  rw [←A,←B,cos_sub,cos_add];ring
 rw [E,intervalIntegral.integral_div,intervalIntegral.integral_add (band_int k _) (band_int k _),←bandRow,←bandRow,actual_band_null,actual_band_null,add_zero,zero_div]
theorem actual_low_sin_null(k l n j:ℕ):
 (∫t in lo..hi,cos t^k*cos (lowFreq l j*t)*sin (longFreq k l n*t))=0:=by
 let f:=fun t=>cos t^k*cos (lowFreq l j*t)*sin (longFreq k l n*t)
 have E:=intervalIntegral.integral_comp_neg (f:=f) (a:=lo) (b:=hi)
 have A:-hi=lo:=by unfold hi lo;ring
 have B:-lo=hi:=by unfold hi lo;ring
 rw [A,B] at E
 have O:(fun t=>f (-t))=fun t=>-f t:=by
  funext t;dsimp [f];simp [cos_neg,sin_neg,mul_neg]
 rw [O,intervalIntegral.integral_neg] at E
 change -(∫t in lo..hi,f t)=(∫t in lo..hi,f t) at E
 change (∫t in lo..hi,f t)=0
 linarith
#print axioms actual_band_null
#print axioms actual_low_cos_null
#print axioms actual_low_sin_null
end AdS5CFT4.Protected.GlobalKKHKLL
