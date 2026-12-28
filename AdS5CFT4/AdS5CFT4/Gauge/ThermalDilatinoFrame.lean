import AdS5CFT4.Gauge.RNDiracClifford
import AdS5CFT4.Moduli.D3BlackEinstein
/-! Actual static orthonormal fünfbein for the neutral AdS5 black
D3 exterior; dimension order (r,x¹,x²,x³,t). Unlike the charged
AdS2 product, all three spatial directions contribute. Verify
the literal ordinary coframe jets and Cartan torsion equations.
The true ingoing-frame change is handled separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Set Filter
open AdS5CFT4.Moduli.Black (lapse lapseD lapse_derivative)
open RNDirac (Ix eta)
open scoped Topology

def scale (L f r:ℝ)(i:Ix):ℝ:=if i=0 then (sqrt f)⁻¹ else if i=4 then sqrt f else r/L
def viel (L f r:ℝ)(a μ:Ix):ℝ:=if a=μ then scale L f r a else 0
def inverseViel (L f r:ℝ)(a μ:Ix):ℝ:=if a=μ then (scale L f r a)⁻¹ else 0
def induced (L f r:ℝ)(μ ν:Ix):ℝ:=
  ∑a:Ix,eta a*viel L f r a μ*viel L f r a ν
theorem scale_ne {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(i:Ix):scale L f r i≠0:=by
  unfold scale;split_ifs <;>positivity

theorem actual_inverse {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(i j:Ix):
    (∑a:Ix,viel L f r i a*inverseViel L f r a j)=if i=j then 1 else 0:=by
  simp [viel,inverseViel,ite_mul,mul_ite]
  split_ifs with E
  · subst j;simp [scale_ne hl hf hr]
  · simp [E]

theorem physical_metric {L f r:ℝ}(hf:0<f)(u v:Ix→ℝ):
    (∑i:Ix,∑j:Ix,u i*induced L f r i j*v j)=
      u 0*v 0/f+(r/L)^2*(u 1*v 1+u 2*v 2+u 3*v 3)-f*u 4*v 4:=by
  norm_num [induced,eta,viel,scale,Fin.sum_univ_succ]
  rw [←mul_assoc]
  have E:(sqrt f)^2=f:=sq_sqrt hf.le
  have S:sqrt f≠0:=(sqrt_pos.mpr hf).ne'
  field_simp [S,hf.ne']
  rw [E];ring

def scaleD (L f D:ℝ)(i:Ix):ℝ:=if i=0 then -D/(2*(sqrt f)^3) else if i=4 then D/(2*sqrt f) else 1/L
def de (L f D:ℝ)(ν a μ:Ix):ℝ:=if ν=0 ∧ a=μ then scaleD L f D a else 0

theorem exterior_positive {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):0<lapse L H r:=by
  unfold lapse
  have Q:H^4<r^4:=pow_lt_pow_left₀ hr hh.le (by decide :4≠0)
  apply div_pos _ (sq_pos_of_pos hl)
  have rp:0<r:=hh.trans hr
  apply sub_pos.mpr
  rw [div_lt_iff₀ (sq_pos_of_pos rp)]
  calc H^4<r^4:=Q
       _=r^2*r^2:=by ring

theorem true_scale_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(i:Ix):
    HasDerivAt (fun t=>scale L (lapse L H t) t i) (scaleD L (lapse L H r) (lapseD L H r) i) r:=by
  have A:=lapse_derivative L H (hh.trans hr)
  have hf:=exterior_positive hl hh hr
  have E:=A.sqrt hf.ne'
  have S:0<sqrt (lapse L H r):=sqrt_pos.mpr hf
  unfold scale scaleD
  split_ifs
  · apply (E.inv S.ne').congr_deriv
    field_simp [S.ne'] <;>ring
  · exact E
  · simpa using (hasDerivAt_id' r).div_const L

theorem actual_viel_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(a μ:Ix):
    HasDerivAt (fun t=>viel L (lapse L H t) t a μ)
      (de L (lapse L H r) (lapseD L H r) 0 a μ) r:=by
  unfold viel de
  by_cases E:a=μ
  · subst μ;simp;exact true_scale_jet hl hh hr a
  · simp [E];exact hasDerivAt_const _ _

/-- Lower Lorentz-index connection from the actual torsion equations. -/
def omega (L f D:ℝ)(μ a b:Ix):ℝ:=
  if μ=0 then 0 else if a=μ ∧ b=0 then
    (if μ=4 then -D/2 else sqrt f/L)
  else if b=μ ∧ a=0 then
    -(if μ=4 then -D/2 else sqrt f/L)
  else 0

theorem metric_compatible (L f D:ℝ)(μ a b:Ix):omega L f D μ a b+omega L f D μ b a=0:=by
  unfold omega
  split_ifs <;>simp_all <;>ring

theorem coframe_torsion {L f r:ℝ}(hl:0<L)(hf:0<f)(D:ℝ)(ν a μ:Ix):
    de L f D ν a μ-de L f D μ a ν+
      ∑j:Ix,eta a*(omega L f D ν a j*viel L f r j μ-omega L f D μ a j*viel L f r j ν)=0:=by
  have S:0<sqrt f:=sqrt_pos.mpr hf
  fin_cases ν <;>fin_cases a <;>fin_cases μ <;>
    norm_num [de,scaleD,omega,eta,viel,scale,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',S.ne'] <;>ring
#print axioms actual_inverse
#print axioms physical_metric
#print axioms actual_viel_jet
#print axioms coframe_torsion
end AdS5CFT4.Gauge.ThermalDilatino
