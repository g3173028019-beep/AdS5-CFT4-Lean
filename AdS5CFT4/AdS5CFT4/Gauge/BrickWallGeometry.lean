import AdS5CFT4.Moduli.D3BlackThermal
import AdS5CFT4.Gauge.KKThermalOptical
/-! Actual near-horizon black D3 optical volume. The fixed
regular coordinate is the previously checked r=H+Hs²/L²;
its true proper radial distance ρ(s)/s→1, and not just
a guessed coordinate cutoff. k=0 (five-dimensional zero
mode), k=5 (ten-dimensional optical angular measure). -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real Matrix Filter Set
open scoped Topology
open AdS5CFT4.Moduli.Black
def surface(L H:ℝ):ℝ:=2*H/L^2
def warp(L H s:ℝ):ℝ:=tipR L H s/L
def redshift(L H s:ℝ):ℝ:=sqrt (lapse L H (tipR L H s))
def measureK(k:ℕ)(L H s:ℝ):ℝ:=
    radialElement L H s*warp L H s^3*L^k/redshift L H s^(4+k)
def regularK(k:ℕ)(L H s:ℝ):ℝ:=
    tipA L H s*warp L H s^3*L^k/(sqrt (tipQ L H s))^(4+k)
theorem exact_redshift {L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    redshift L H s=s*sqrt (tipQ L H s):=by
  rw [redshift,tip_lapse hL hH,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
theorem redshift_positive {L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    0<redshift L H s:=by
  rw [exact_redshift hL hH hs]
  exact mul_pos hs (sqrt_pos.mpr (tipQ_pos hL hH s))
theorem warp_positive {L H:ℝ}(hL:0<L)(hH:0<H)(s:ℝ):0<warp L H s:=by
  unfold warp
  exact div_pos (tipR_pos hL hH s) hL
def opticalDiag(k:ℕ)(L H s:ℝ):Fin 4 ⊕ Fin k→ℝ:=Sum.elim
  (fun i=>if i=0 then (radialElement L H s/redshift L H s)^2 else (warp L H s/redshift L H s)^2)
  (fun _=>(L/redshift L H s)^2)
def opticalGram(k:ℕ)(L H s:ℝ):Matrix (Fin 4 ⊕ Fin k) (Fin 4 ⊕ Fin k) ℝ:=
    Matrix.diagonal (opticalDiag k L H s)
def originalOpticalDiag(k:ℕ)(L H s:ℝ):Fin 4 ⊕ Fin k→ℝ:=Sum.elim
    (fun i=>if i=0 then ((deriv (tipR L H) s)^2/lapse L H (tipR L H s))/lapse L H (tipR L H s)
      else warp L H s^2/lapse L H (tipR L H s))
    (fun _=>L^2/lapse L H (tipR L H s))
theorem original_optical_metric(k:ℕ){L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    opticalGram k L H s=Matrix.diagonal (originalOpticalDiag k L H s):=by
  have F:0<lapse L H (tipR L H s):=by rw [tip_lapse hL hH];exact mul_pos (sq_pos_of_pos hs) (tipQ_pos hL hH s)
  have E: redshift L H s^2=lapse L H (tipR L H s):=sq_sqrt F.le
  have R: radialElement L H s^2=(deriv (tipR L H) s)^2/lapse L H (tipR L H s):=by
    unfold radialElement
    exact sq_sqrt (div_nonneg (sq_nonneg _) F.le)
  apply congrArg Matrix.diagonal
  funext i
  cases i with
  | inl i =>
    unfold opticalDiag originalOpticalDiag
    simp only [Sum.elim_inl]
    split_ifs <;>rw [div_pow,E] <;>try rw [R]
  | inr i =>
    unfold opticalDiag originalOpticalDiag
    simp only [Sum.elim_inr]
    rw [div_pow,E]
theorem determinant_read(k:ℕ){L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    det (opticalGram k L H s)=measureK k L H s^2:=by
  have R:=redshift_positive hL hH hs
  rw [opticalGram,det_diagonal,Fintype.prod_sum_type]
  simp [opticalDiag,Fin.prod_univ_succ,measureK,div_pow,pow_add,pow_mul]
  field_simp [R.ne']
  ring
theorem actual_optical_density(k:ℕ){L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    sqrt (det (opticalGram k L H s))=measureK k L H s:=by
  have R:=redshift_positive hL hH hs
  have W:=warp_positive hL hH s
  rw [determinant_read k hL hH hs,sqrt_sq]
  unfold measureK radialElement
  positivity
theorem actual_measure_factor(k:ℕ){L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s):
    measureK k L H s=regularK k L H s/s^(4+k):=by
  rw [measureK,regularK,radial_measure_regular hL hH hs.ne',exact_redshift hL hH hs,mul_pow]
  ring
theorem regular_cont(k:ℕ){L H:ℝ}(hL:0<L)(hH:0<H):Continuous (regularK k L H):=by
  have R:Continuous (tipR L H):=by unfold tipR;fun_prop
  have N:∀s:ℝ,tipR L H s^2*L^2≠0:=fun s=>mul_ne_zero (pow_ne_zero _ (tipR_pos hL hH s).ne') (pow_ne_zero _ hL.ne')
  have Q:Continuous (tipQ L H):=by
    have A:Continuous (fun s:ℝ=>(H/L^2)*(tipR L H s+H)*((tipR L H s)^2+H^2)):=by fun_prop
    have B:Continuous (fun s:ℝ=>(tipR L H s)^2*L^2):=by fun_prop
    exact A.div B N
  have C:Continuous (fun s=>warp L H s):=by unfold warp tipR;fun_prop
  unfold regularK
  exact (((tipA_cont hL hH).mul (C.pow 3)).mul continuous_const).div
    (Q.sqrt.pow _) (fun s=>pow_ne_zero _ (sqrt_pos.mpr (tipQ_pos hL hH s)).ne')
theorem horizon_regular(k:ℕ){L H:ℝ}(hL:0<L)(hH:0<H):
    regularK k L H 0=(H/L)^3*L^k/surface L H^(4+k):=by
  have P:0<2*H/L^2:=by positivity
  have A:tipA L H 0=1:=by
    simp [tipA,Qzero hL hH,hL.ne',hH.ne']
  have W:warp L H 0=H/L:=by simp [warp,tipR]
  rw [regularK,A,W,Qzero hL hH,sqrt_sq P.le,one_mul,surface]
#print axioms original_optical_metric
#print axioms actual_optical_density
#print axioms actual_measure_factor
#print axioms horizon_regular
end AdS5CFT4.Gauge.BrickWall
