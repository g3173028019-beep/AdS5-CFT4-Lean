import AdS5CFT4.Gauge.BulkSoundForcedRadial
import AdS5CFT4.Gauge.BulkSoundMetricMode

/-! # Unit source really solves the original scalar-channel wave equation
Build a regular ingoing amplitude for arbitrary admissible horizon/source
data and check the field with its actual derivatives. The finite part is
the measured normalizable coefficient after the four-dimensional log subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter MeasureTheory
open ShearVolterra (Seg)
open scoped Topology

def drivenY (c q H j : ℂ) (t : ℝ) := j*source c q t+(t:ℂ)^2*hall H (totalD c q H j) t
def drivenV (c q H j : ℂ) (t : ℝ) := j*sourceD c q t+2*(t:ℂ)*hall H (totalD c q H j) t+
  (t:ℂ)^2*extn (totalD c q H j) t
def forcedZ (c q H j : ℂ) (t : ℝ) := ing (c*q) t*drivenY c q H j t

theorem vals {c q : ℂ} (hg : IsUnit (den c)) (u : Seg) :
    ((u:ℝ):ℂ)^2*bFun c q u=coefB c q u ∧ ((u:ℝ):ℂ)^2*vFun c q u=coefV c q u := by
  have rE : rMap c u=r c u := by change _*1+_*(((u:ℝ):ℂ)^4-6)+_*((u:ℝ):ℂ)^3+_*((u:ℝ):ℂ)^2+_*((u:ℝ):ℂ)+3=_;unfold r;ring
  constructor
  · change ((u:ℝ):ℂ)^2*((2*I*c*q)*(((u:ℝ):ℂ)^2*(invDen c u)^2))=_
    rw [iv_val hg];unfold coefB;ring
  · change ((u:ℝ):ℂ)^2*(lead c q*(((u:ℝ):ℂ)*(invDen c u)^3)+q^2*(rMap c u*(1+(u:ℝ):ℂ)⁻¹*(invDen c u)^3))=_
    rw [rE,iv_val hg];unfold coefV lead;ring

private theorem xu (t : ℝ) : HasDerivAt (fun v : ℝ=>(v:ℂ)) (1:ℂ) t := (hasDerivAt_id' t).ofReal_comp
theorem driven_field_der (c q H j : ℂ) {t : ℝ} (ht : 0<t) : HasDerivAt (drivenY c q H j) (drivenV c q H j t) t := by
  apply (((source_der ht c q).1.const_mul j).add (((xu t).pow 2).mul (hall_d H (totalD c q H j) t))).congr_deriv
  unfold drivenV;simp only [Pi.pow_apply];ring

theorem driven_regular {c q H j : ℂ} (ok : good c q) (balance : moment (totalR c q H j)=0)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    ∃m:ℂ,HasDerivAt (drivenV c q H j) m t ∧ regular c q t (drivenY c q H j t) (drivenV c q H j t) m=0 := by
  let U:=totalD c q H j
  let y:=hall H U t
  let d:=extn U t
  let R:=totalR c q H j
  obtain ⟨v,vd,eq⟩:=projected_D ok.1 (total_fixed ok H j) balance ht
  let u:Seg:=⟨t,ht.1.le,ht.2.le⟩
  have hp : 1+(t:ℂ)≠0 := by exact_mod_cast (show 1+t≠0 by linarith [ht.1])
  have hg : g c t≠0:=g_nz ok.1 u
  have E : (t:ℂ)^2*extn R t=coefB c q t*d+coefV c q t*y+j*((t:ℂ)^2*subR c q t ((t:ℂ)*(Real.log t:ℂ))/(g c t)^3) := by
    have e:=congrArg (fun Z:S=>Z u) (total_splitting c q H j)
    change R u=bFun c q u*U u+vFun c q u*totalY c q H j u+j*srcF c q u at e
    rw [show extn R t=R u from ext_val R u,e,←hval,source_val ok.1]
    rw [show d=U u from ext_val U u,←(vals (q:=q) ok.1 u).1,←(vals (q:=q) ok.1 u).2]
    change _= _+_+_;dsimp only [u,y,U];ring
  let l:ℂ:=(Real.log t:ℂ)
  let m:=j*rawS2 c q t l+2*y+4*(t:ℂ)*d+(t:ℂ)^2*v
  refine ⟨m,?_,?_⟩
  · apply ((((source_der ht.1 c q).2.const_mul j).add (((xu t).const_mul 2).mul (hall_d H U t))).add (((xu t).pow 2).mul vd)).congr_deriv
    unfold m y d;simp only [Pi.pow_apply];ring
  · have J:=jet_residual hp c q l
    have D:=in_divergence hg hp q y d v
    have W : coefA c t*v+coefAd c t*d+coefB c q t*d+coefV c q t*y =
        -(j*((t:ℂ)^2*subR c q t ((t:ℂ)*(Real.log t:ℂ))/(g c t)^3)) := by
      change coefA c t*v+coefAd c t*d= -((t:ℂ)^2*extn R t) at eq
      rw [E] at eq;linear_combination eq
    have C : regular c q t (drivenY c q H j t) (drivenV c q H j t) m =
      j*regular c q t (rawS c q t l) (rawS1 c q t l) (rawS2 c q t l)+
      regular c q t ((t:ℂ)^2*y) (2*t*y+(t:ℂ)^2*d) (2*y+4*t*d+(t:ℂ)^2*v) := by
      unfold regular drivenY drivenV source sourceD m;dsimp only [y,d,U,l];ring
    rw [C,J,D,W];dsimp only [l];field_simp [hg];ring

theorem unit_readout {c q : ℂ} (ne : evans c q≠0) :
    let H:= -(sourceMoment c q)/evans c q
    drivenY c q H 1 0=1 ∧
    Tendsto (fun u : ℝ=>(drivenY c q H 1 u-source c q u)/(u:ℂ)^2) (𝓝[>] 0) (𝓝 (finitePart c q)) := by
  dsimp only
  constructor
  · simp [drivenY,source_unit]
  · let H:= -(sourceMoment c q)/evans c q
    have e:= (hall_d H (totalD c q H 1) 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    have A : hall H (totalD c q H 1) 0=finitePart c q := by
      rw [show (0:ℝ)=(VectorShear.zero:ℝ) by rfl,hval]
      change H*(profile c q VectorShear.zero)+1*(sourceY c q VectorShear.zero)=_
      unfold H finitePart;ring
    rw [A] at e;apply e.congr';filter_upwards [self_mem_nhdsWithin] with t ht;change 0<t at ht
    unfold drivenY H;field_simp [ofReal_ne_zero.mpr ht.ne'];ring

/-- For any frequency off the acoustic determinant zero, this unit-source field
solves the original Schwarzschild master equation with ordinary derivatives. -/
theorem unit_original {c q : ℂ} (ok : good c q) (ne : evans c q≠0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    let H:= -(sourceMoment c q)/evans c q
    let Z:=forcedZ c q H 1
    master (c*q) q t (Z t) (deriv Z t) (deriv (deriv Z) t)=0 := by
  dsimp only
  let H:= -(sourceMoment c q)/evans c q
  let Y:=drivenY c q H 1
  let V:=drivenV c q H 1
  obtain ⟨m,md,ODE⟩:=driven_regular ok (source_balance c q ne) ht
  let ZD:=fun s : ℝ=>ing (c*q) s*(V s+ingLog (c*q) s*Y s)
  have zder {v : ℝ} (h : v∈Ioo (0:ℝ) 1) : HasDerivAt (forcedZ c q H 1) (ZD v) v := by
    apply ((ing_deriv h (c*q)).mul (driven_field_der c q H 1 h.1)).congr_deriv;unfold ZD V Y;ring
  have D:=(ing_deriv ht (c*q)).mul (md.add ((ingLog_deriv ht (c*q)).mul (driven_field_der c q H 1 ht.1)))
  have M : HasDerivAt ZD
      (ing (c*q) t*(m+2*ingLog (c*q) t*V t+(ingLog' (c*q) t+(ingLog (c*q) t)^2)*Y t)) t := by
    apply D.congr_deriv;dsimp only [V,Y,H,Pi.add_apply,Pi.mul_apply];ring
  have loc:deriv (forcedZ c q H 1)=ᶠ[𝓝 t]ZD := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs;exact (zder hs).deriv
  rw [(M.congr_of_eventuallyEq loc).deriv,(zder ht).deriv]
  change master (c*q) q t (ing (c*q) t*Y t) (ing (c*q) t*(V t+ingLog (c*q) t*Y t)) _=_
  have hn:f (t:ℂ)≠0 := by unfold f;exact_mod_cast (show 1-t^2≠0 by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])])
  rw [remove_ingoing hn (by exact_mod_cast (show 1+t≠0 by linarith [ht.1]))]
  change _*regular c q t (Y t) (V t) m=0;rw [show regular c q t (Y t) (V t) m=0 from ODE,mul_zero]

#print axioms unit_original
#print axioms driven_regular
#print axioms unit_readout
end AdS5CFT4.Gauge.BulkSound
