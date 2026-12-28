import AdS5CFT4.Gauge.TensorMomentumUVData
/-! Recovery of the original nonzero-momentum tensor canonical rows
from the bounded logarithmically-subtracted UV Euler state. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
theorem uv_rowsK {e:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (extn V.1) (extn V.2 u) u ∧
    HasDerivAt (extn V.2) (-(B.a:ℂ)^2*src*residueK e k (us B u)-5*extn V.2 u/(u:ℂ)
      -(B.a:ℂ)^2*regMassK e k (us B u)*extn V.1 u-(B.a:ℂ)*(drift (us B u):ℂ)*extn V.2 u) u:=by
  let x:Seg:=⟨u,h.1.le,h.2.le⟩
  have ev (W:S):extn W u=W x:=ext_val W x
  obtain ⟨N,Q⟩:=physical_rows L.1 L.2 h
  constructor
  · apply N.congr_deriv;rw [ev,ev];simp [uvDataK]
  · apply Q.congr_deriv;simp only [ev]
    change (src*uvHK e k B x+(0-(4+1))*V.2 x)/(u:ℂ)+(0+uvCoefK e k B x*V.1 x+(uvCoefD B x:ℂ)*V.2 x)=_
    rw [uvHK_eq e k B h.1,uvCoefK_eq]
    unfold uvCoefD uvR us;change _=_
    push_cast;field_simp [ofReal_ne_zero.mpr h.1.ne'] <;>ring
theorem uTensorK_d {e:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensorC e B src V) ((B.a:ℂ)*uSlopeC e B src V u) u:=by
  have r:=us_pos B h.1
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=(sourceC_d e r).scomp_of_eq u (us_d B u) (by rfl)
  apply ((D.const_mul src).add ((U.pow 4).mul (uv_rowsK L h).1)).congr_deriv
  unfold uSlopeC;simp only [Complex.real_smul];push_cast;simp only [Pi.pow_apply,OfNat.ofNat]
  field_simp [ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem uSlopeK_d {e q:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V)
    (eff:e^2=q^2+(k:ℂ)^2) {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uSlopeC e B src V) ((B.a:ℂ)*(-((drift (us B u):ℂ)-3/(us B u:ℂ))*uSlopeC e B src V u-massK q k (us B u)*uTensorC e B src V u)) u:=by
  have r:=us_interior B h
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=(sourceCDD_d e r.1).scomp_of_eq u (us_d B u) (by rfl)
  obtain ⟨N,Z⟩:=uv_rowsK L h
  apply (((D.const_mul src).add (((U.pow 3).mul N).const_mul 4)).add (((U.pow 4).mul Z).div_const (B.a:ℂ))).congr_deriv
  have H:sourceCDD e (us B u)+((↑(drift (us B u))-3/(us B u:ℂ)))*sourceCD e (us B u)+massK q k (us B u)*sourceC e (us B u)=
      (us B u:ℂ)^4*residueK e k (us B u):=sourceK_residue eff r
  have M:regMassK e k (us B u)=4*(drift (us B u):ℂ)/(us B u:ℂ)+massK q k (us B u):=by
    unfold regMassK;rw [regMassC_eq e r.1,massK_exact eff r];ring
  rw [M];simp only [Complex.real_smul,Pi.pow_apply];unfold uSlopeC uTensorC
  push_cast
  have A:(B.a:ℂ)≠0:=ofReal_ne_zero.mpr (band_a_pos B).ne'
  have c:(u:ℂ)≠0:=ofReal_ne_zero.mpr h.1.ne'
  unfold us at *;push_cast at *
  field_simp [A,c] at H ⊢
  linear_combination src*H
theorem uCanonK_d {e q:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V)
    (eff:e^2=q^2+(k:ℂ)^2) {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uCanonC e B src V) ((B.a:ℂ)*(q^2/(black (us B u):ℂ)+(k:ℂ)^2)/(us B u:ℂ)^3*uTensorC e B src V u) u:=by
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  have U:=us_d B u
  have F:HasDerivAt (fun x:ℝ=>black (us B x)) (-4*(us B u)^3*B.a) u:=by
    apply ((U.pow 4).const_sub 1).congr_deriv;norm_num <;>ring
  have C:HasDerivAt (fun x:ℝ=>(black (us B x):ℂ)/(us B x:ℂ)^3) _
      u:=F.ofReal_comp.div (U.ofReal_comp.pow 3) (pow_ne_zero _ (ofReal_ne_zero.mpr r.1.ne'))
  apply (C.mul (uSlopeK_d L eff h)).congr_deriv
  unfold drift massK;push_cast
  try simp only [Pi.pow_apply]
  field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
theorem uTensorK_canonical_d {e:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensorC e B src V) ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*uCanonC e B src V u) u:=by
  apply (uTensorK_d L h).congr_deriv
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  unfold uCanonC;field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
#print axioms uTensorK_canonical_d
#print axioms uCanonK_d
end AdS5CFT4.Gauge.TensorMomentum

