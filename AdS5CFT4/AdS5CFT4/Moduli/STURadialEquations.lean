import AdS5CFT4.Moduli.STUStaticRicci
import AdS5CFT4.Moduli.STUElectric
/-! Independent canonical STU Einstein–Maxwell–scalar equations on
the positive exterior patch. With the common factor exp(−2V) removed,
the three physical Ricci components simplify by exact symmetric
polynomial identities. The scalar action uses log Xᵢ with sum zero,
canonical kinetic metric 1/2 Σ(d log Xᵢ)² and potential −4/L² Σ Xᵢ⁻¹. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set Ix
open scoped Topology BigOperators
def tempR(Q:Charge)(M r:ℝ):ℝ:=temporal (UD Q M r) (VD Q M r) (WD Q r) (UDD Q M r)
def radR(Q:Charge)(M r:ℝ):ℝ:=radial (UD Q M r) (VD Q M r) (WD Q r) (UDD Q M r) (WDD Q r)
def spatR(Q:Charge)(M r:ℝ):ℝ:=spatial (UD Q M r) (VD Q M r) (WD Q r) (WDD Q r)
theorem spatial_R {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    spatR Q M r= -4*r^2*bsum Q r/(3*D Q M r)+2*M*r^2*qs Q r/(3*D Q M r):=by
  calc
    _= -2*r^2/(3*D Q M r)*(P Q r*(c Q r^2-c2 Q r)-M*(c Q r-r^2*c2 Q r)):=by
      unfold spatR spatial UD VD WD WDD Z DD
      field_simp [rp.ne',dp.ne']
      unfold D;ring
    _=_:=by rw [bsum_identity rp qp,qs_identity rp qp];ring
theorem temporal_minus_spatial {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    tempR Q M r-spatR Q M r= -2*M*r^2*qs Q r/D Q M r:=by
  rw [←qs_identity rp qp]
  unfold tempR spatR temporal spatial UD VD WD UDD WDD ZD Z DD DDD
  field_simp [rp.ne',dp.ne']
  unfold D;ring
theorem radial_minus_temporal {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    radR Q M r-tempR Q M r=2*r^2*(c2 Q r-c Q r^2/3):=by
  unfold radR tempR radial temporal UD VD WD UDD WDD
  field_simp [rp.ne'];ring
theorem scalar_trace(Q:Charge)(r:ℝ):
    (XD Q 0 r^2+XD Q 1 r^2+XD Q 2 r^2)/2=2*r^2*(c2 Q r-c Q r^2/3):=by
  unfold XD c c2;ring
def sourceE(Q:Charge)(M L r:ℝ):ℝ:=eScaled Q M L r 0+eScaled Q M L r 1+eScaled Q M L r 2
def sourceP(Q:Charge)(M L r:ℝ):ℝ:=pScaled Q M L r 0+pScaled Q M L r 1+pScaled Q M L r 2
def sourceK(Q:Charge)(r:ℝ):ℝ:=(XD Q 0 r^2+XD Q 1 r^2+XD Q 2 r^2)/2
theorem measured_source {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M):
    sourceE Q M L r=4*M*r^2/D Q M r*qs Q r ∧
    sourceP Q M L r=r^2/D Q M r*bsum Q r:=by
  constructor
  · unfold sourceE qs
    rw [measured_eScaled lp rp qp dp mp,measured_eScaled lp rp qp dp mp,measured_eScaled lp rp qp dp mp]
    ring
  · unfold sourceP bsum
    rw [measured_pScaled lp rp qp dp,measured_pScaled lp rp qp dp,measured_pScaled lp rp qp dp]
    ring
def sourceCoeff(Q:Charge)(M L z:ℝ):Ix→ℝ
  | .t=> -4/3*sourceP Q M L z-sourceE Q M L z/3
  | .r=> -4/3*sourceP Q M L z-sourceE Q M L z/3+sourceK Q z
  | .x _=> -4/3*sourceP Q M L z+sourceE Q M L z/6
theorem component_Einstein {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M):
    tempR Q M r=sourceCoeff Q M L r t ∧ radR Q M r=sourceCoeff Q M L r Ix.r ∧
    ∀i:Fin 3,spatR Q M r=sourceCoeff Q M L r (x i):=by
  have e:=measured_source lp rp qp dp mp
  have a:=spatial_R rp qp dp
  have b:=temporal_minus_spatial rp qp dp
  have d:=radial_minus_temporal rp qp dp
  simp only [sourceCoeff,e.1,e.2]
  unfold sourceK
  rw [scalar_trace]
  simp only [div_eq_mul_inv,mul_inv_rev] at a b d ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination a+b
  · linear_combination a+b+d
  · intro i;linear_combination a
theorem true_Einstein {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M)(i j:Ix):
    ricci (U Q M L) (V Q M L) (W Q L) r i j=
      exp (-2*V Q M L r)*metric (U Q M L r) (V Q M L r) (W Q L r) i j*sourceCoeff Q M L r i:=by
  have Dcont:ContinuousAt (D Q M) r:=(D_jet rp qp M).continuousAt
  have near:∀ᶠ z in 𝓝 r,0<z ∧ 0<D Q M z:=(eventually_gt_nhds rp).and
    (Dcont.tendsto.eventually (eventually_gt_nhds dp))
  have N:∀ᶠ z in 𝓝 r,HasDerivAt (U Q M L) (UD Q M z) z ∧
      HasDerivAt (V Q M L) (VD Q M z) z ∧ HasDerivAt (W Q L) (WD Q z) z:=
    near.mono (fun z h=>⟨U_jet (L:=L) h.1 qp h.2,V_jet (L:=L) h.1 qp h.2,W_jet (L:=L) h.1 qp⟩)
  rw [actual_Ricci N (U_jet rp qp dp) (V_jet rp qp dp) (W_jet rp qp) (UD_jet rp qp dp) (VD_jet rp qp dp)
      (WD_jet rp qp) i j,normalized_Ricci]
  obtain ⟨a,b,c⟩:=component_Einstein lp rp qp dp mp
  cases i
  · rw [←a];rfl
  · rw [←b];rfl
  · rw [←c];rfl
#print axioms spatial_R
#print axioms temporal_minus_spatial
#print axioms radial_minus_temporal
#print axioms true_Einstein
end AdS5CFT4.Moduli.STU
