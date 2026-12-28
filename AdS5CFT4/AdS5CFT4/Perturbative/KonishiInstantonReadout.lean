import AdS5CFT4.Perturbative.KonishiInstantonLog
import AdS5CFT4.Perturbative.KonishiInstantonGrassmann
/-! # Leading SU(2) one-instanton Konishi logarithm in the fixed-4d regulator

The physical external inputs are the K^{(8)} profile and measure of
(2.17),(1.3), and the Born normalization (2.12) in
Alday–Korchemsky arXiv:1605.06346. The actual top exterior coefficient
and the measured log cutoff have been computed independently.
Standard conformal two-point readout: a term c log R (relative to the
Born factor) corresponds to anomalous dimension -c/2. This readout is
only the selected leading instanton contribution, not all orders.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Filter
open AdS5CFT4.Protected.Witten (E4)
open AdS5CFT4.Localization.BPSTConnection (X n2)
open AdS5CFT4.Localization.BPSTBerezin (insert)
open scoped Topology

def born (R : ℝ) := 36/((4*π^2)^2*R^4)
def ratio (g : ℝ) (y : E4) (T : ℝ) :=
  measureWeight g*(profileWeight g)^2*‖y‖^8*cutoff y T/born ‖y‖

theorem physical_berezin_shape {r : ℝ} (hr : 0<r) (a : X) (y : E4) :
    insert r a (twoPositions 0 (fun i=>y i)) (fun _=>1)=((‖y‖^8:ℝ):ℂ) := by
  rw [actual_KK_Berezin hr,sub_zero]
  have E : n2 (fun i=>y i)=‖y‖^2 := by rw [EuclideanSpace.real_norm_sq_eq];rfl
  rw [E]
  push_cast
  ring

theorem normalized_log {g : ℝ} (hg : g≠0) {y : E4} (hy : y≠0) :
    Tendsto (fun T:ℝ=>ratio g y T/T) atTop (𝓝 (9*g^4/(40*π^4))) := by
  let C := measureWeight g*(profileWeight g)^2*‖y‖^8/born ‖y‖
  have E := (actual_cutoff_logarithm hy).const_mul C
  have F : C*(π^2/(10*‖y‖^12))=9*g^4/(40*π^4) := by
    unfold C born
    rw [actual_normalization hg]
    field_simp [pi_ne_zero,(norm_pos_iff.mpr hy).ne'] <;> ring
  rw [F] at E
  apply E.congr
  intro T
  unfold C ratio
  ring

def gammaRead (q : ℝ) := -q/2

theorem anomalous_dimension_readout {g : ℝ} (hg : g≠0) {y : E4} (hy : y≠0) :
    Tendsto (fun T:ℝ=>gammaRead (ratio g y T/T)) atTop
      (𝓝 (-(9/5:ℝ)*(g^2/(4*π^2))^2)) := by
  have E := (normalized_log hg hy).neg.div_const 2
  unfold gammaRead
  convert E using 1
  field_simp [pi_ne_zero] <;> ring

#print axioms physical_berezin_shape
#print axioms normalized_log
#print axioms anomalous_dimension_readout
end AdS5CFT4.Perturbative.KonishiInstanton
