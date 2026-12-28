import AdS5CFT4.Moduli.TenS5GaugeMixedCSStress
import AdS5CFT4.Moduli.TenS5GaugeKineticEinstein
import AdS5CFT4.Gauge.KKNonAbelianPfaffianMatrix
import AdS5CFT4.Gauge.KKNonAbelianElectricForm
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedCSWeighted
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open GaugeMixedCSStress ChiralUniversalMixedHodge
open scoped Matrix BigOperators
section PureGauge
variable {H V:Type*}[Fintype H][Fintype V]
/-- Actual F-only nonholonomic bracket, two horizontal entries and one
vertical. Metric orthonormal frame with diagonal signature weight. -/
def br(F:H→H→V→ℝ):H⊕V→H⊕V→H⊕V→ℝ
 | .inl a,.inl b,.inr m=>F a b m
 | _,_,_=>0
def gamma(F:H→H→V→ℝ)(s:H⊕V→ℝ)(i j k:H⊕V):ℝ:=s k*(br F i j k-br F j k i+br F k i j)/2
def riem(F:H→H→V→ℝ)(s:H⊕V→ℝ)(i j k l:H⊕V):ℝ:=
 ∑n,(gamma F s j k n*gamma F s i n l-gamma F s i k n*gamma F s j n l-br F i j n*gamma F s n k l)
def ric(F:H→H→V→ℝ)(s:H⊕V→ℝ)(i j:H⊕V):ℝ:=∑a,riem F s a i j a
/-- Actual selected pure F² Ricci mixed row. ∂Γ and background/T
jet terms separately isolated; F-only bracket no mixed F² curvature. -/
lemma actual_Fsquare_zero(F:H→H→V→ℝ)(s:H⊕V→ℝ)(μ:H)(m:V):ric F s (.inl μ) (.inr m)=0:=by
 unfold ric;apply sum_eq_zero;intro a _;unfold riem;apply sum_eq_zero;intro n _
 cases a <;>cases n <;>simp [gamma,br]
end PureGauge
lemma actual_det_action(D:Mat)(u:I→Vec):det6 (fun i=>action D (u i))=det6 u*D.det:=by
 unfold det6
 have E:Matrix.of (fun i=>action D (u i))=(Matrix.of u)*Dᵀ:=by
   ext i j
   change (D*ᵥu i) j= _
   simp [Matrix.mulVec,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,mul_comm]
 rw [E,Matrix.det_mul,Matrix.det_transpose]
def wdet(D:Mat)(a:ℝ)(p q:Pair)(y W:Vec):ℝ:=det6 ![action D⁻¹ (cartAxis p.1),action D⁻¹ (cartAxis p.2),action D⁻¹ (cartAxis q.1),action D⁻¹ (cartAxis q.2),a⁻¹•action D y,action D⁻¹ W]
lemma actual_wdet(D:Mat)(hd:D.det=1)(a:ℝ)(p q:Pair)(y W:Vec):
 wdet D a p q y W=det6 ![cartAxis p.1,cartAxis p.2,cartAxis q.1,cartAxis q.2,a⁻¹•action (D*D) y,W]:=by
 have E(v:Vec):action D (action D⁻¹ v)=v:=by
   unfold action;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [hd];norm_num)),Matrix.one_mulVec]
 have C:action D (a⁻¹•action D y)=a⁻¹•action (D*D) y:=by unfold action;rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 let u:I→Vec:=![action D⁻¹ (cartAxis p.1),action D⁻¹ (cartAxis p.2),action D⁻¹ (cartAxis q.1),action D⁻¹ (cartAxis q.2),a⁻¹•action D y,action D⁻¹ W]
 have S:(fun i=>action D (u i))=(![cartAxis p.1,cartAxis p.2,cartAxis q.1,cartAxis q.2,a⁻¹•action (D*D) y,W]:I→Vec):=by funext i;fin_cases i <;>simp [u,E,C]
 have J:=actual_det_action D u
 rw [S,hd,mul_one] at J
 exact J.symm
def weightedStar(D A B:Mat)(a:ℝ)(y W:Vec):ℝ:=∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*wdet D a p q y W
lemma actual_weightedStar(D A B:Mat)(hd:D.det=1)(a:ℝ)(y W:Vec):
 weightedStar D A B a y W=a⁻¹*matPair (pfMatrix A B) (action (D*D) y) W:=by
 unfold weightedStar
 simp_rw [actual_wdet D hd]
 change pfaffianMixed A B (a⁻¹•action (D*D) y) W=_
 have E:pfaffianMixed A B (a⁻¹•action (D*D) y) W=a⁻¹*pfaffianMixed A B (action (D*D) y) W:=(pfFirst A B W).map_smul _ _
 rw [E,actual_pf_matrix_pair]
/-- True gauge twoform inverse-weighted tangent lift in the isometric
Euclidean coordinates. Symmetric positive square root D standard input. -/
lemma actual_frame_read(D A:Mat)(hs:Dᵀ=D)(E:Matrix I E5 ℝ):
 GaugeKineticEinstein.projected (D*D) A E=
 (D⁻¹*E)ᵀ*(D⁻¹*A*D⁻¹)*(D⁻¹*E):=by
 unfold GaugeKineticEinstein.projected GaugeKineticEinstein.gaugeTensor
 rw [Matrix.mul_inv_rev,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hs]
 simp only [Matrix.mul_assoc]
/-- True selected RR Chern-Simons mixed source with a²=Δ and originals
unit conversions k=L/√a, external √a and internal L/√a, product L.
`angular` is precisely the standard oriented Euclidean Hodge–wedge
determinant identity in frame (Dy/a,D⁻¹E), not an Einstein/source input.
Use earlier actual_frame_read and genuine tangent Q for this frame. -/
theorem actual_RR_CS(D A B:Mat)(hd:D.det=1)(y:Vec)(E:Matrix I E5 ℝ)(m:E5)
 {a L:ℝ}(ap:0<a)(ha:a^2=qWarp (D*D) y)
 (angular:star4wedge (GaugeKineticEinstein.projected (D*D) A E) (GaugeKineticEinstein.projected (D*D) B E) m=weightedStar D A B a y (E.col m)):
 L*rawStress (L/sqrt a) (GaugeKineticEinstein.projected (D*D) A E) (GaugeKineticEinstein.projected (D*D) B E) m=
 L^3/(2*qWarp (D*D) y)*matPair (pfMatrix A B) (E.col m) (action (D*D) y):=by
 let U:Two:=fun i j=>GaugeKineticEinstein.projected (D*D) A E i j
 let V:Two:=fun i j=>GaugeKineticEinstein.projected (D*D) B E i j
 change star4wedge U V m=weightedStar D A B a y (E.col m) at angular
 change L*rawStress (L/sqrt a) U V m= _
 rw [actual_cross_stress (L/sqrt a) U V m,angular,actual_weightedStar D A B hd a y (E.col m),
   matPair_skew (pfMatrix A B) (actual_pf_matrix_skew A B) (E.col m) (action (D*D) y),←ha]
 have Z:(L/sqrt a)^2=L^2/a:=by rw [div_pow,sq_sqrt ap.le]
 rw [Z];field_simp [ap.ne'] <;>ring
#print axioms actual_Fsquare_zero
#print axioms actual_det_action
#print axioms actual_wdet
#print axioms actual_weightedStar
#print axioms actual_frame_read
#print axioms actual_RR_CS
end AdS5CFT4.Moduli.GaugeMixedCSWeighted
