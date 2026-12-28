import AdS5CFT4.Gauge.ShearComplexUVData
import AdS5CFT4.Gauge.ShearRealUVEquation
/-! The bounded logarithmically-subtracted UV solution solves the
original tensor and radial canonical momentum equations, with no
approximation of the true blackening factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
theorem uv_rowsC {ω:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (extn V.1) (extn V.2 u) u ∧
    HasDerivAt (extn V.2) (-(B.a:ℂ)^2*src*residueC ω (us B u)-5*extn V.2 u/(u:ℂ)
      -(B.a:ℂ)^2*regMassC ω (us B u)*extn V.1 u-(B.a:ℂ)*(drift (us B u):ℂ)*extn V.2 u) u:=by
  let x:Seg:=⟨u,h.1.le,h.2.le⟩
  have ev (W:S):extn W u=W x:=ext_val W x
  obtain ⟨N,Q⟩:=physical_rows L.1 L.2 h
  constructor
  · apply N.congr_deriv;rw [ev,ev];simp [uvDataC]
  · apply Q.congr_deriv;simp only [ev]
    change (src*uvHC ω B x+(0-(4+1))*V.2 x)/(u:ℂ)+(0+uvCoefCC ω B x*V.1 x+(uvCoefD B x:ℂ)*V.2 x)=_
    rw [uvHC_eq ω B h.1]
    unfold uvCoefCC uvCoefD uvR us;change _=_
    push_cast;field_simp [ofReal_ne_zero.mpr h.1.ne'] <;>ring
def uTensorC (ω:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    src*sourceC ω (us B u)+(us B u:ℂ)^4*extn V.1 u
def uSlopeC (ω:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    src*sourceCD ω (us B u)+4*((us B u:ℂ)^3*extn V.1 u)+(us B u:ℂ)^4*extn V.2 u/(B.a:ℂ)
def uCanonC (ω:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    (black (us B u):ℂ)/(us B u:ℂ)^3*uSlopeC ω B src V u
theorem uTensorC_d {ω:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensorC ω B src V) ((B.a:ℂ)*uSlopeC ω B src V u) u:=by
  have r:=us_pos B h.1
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=(sourceC_d ω r).scomp_of_eq u (us_d B u) (by rfl)
  apply ((D.const_mul src).add ((U.pow 4).mul (uv_rowsC L h).1)).congr_deriv
  unfold uSlopeC;simp only [Complex.real_smul];push_cast;simp only [Pi.pow_apply,OfNat.ofNat]
  field_simp [ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem uSlopeC_d {ω:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uSlopeC ω B src V) ((B.a:ℂ)*(-((drift (us B u):ℂ)-3/(us B u:ℂ))*uSlopeC ω B src V u-massC ω (us B u)*uTensorC ω B src V u)) u:=by
  have r:=us_interior B h
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=(sourceCDD_d ω r.1).scomp_of_eq u (us_d B u) (by rfl)
  obtain ⟨N,Z⟩:=uv_rowsC L h
  apply (((D.const_mul src).add (((U.pow 3).mul N).const_mul 4)).add (((U.pow 4).mul Z).div_const (B.a:ℂ))).congr_deriv
  have H:sourceCDD ω (us B u)+(↑(drift (us B u))-3/(us B u:ℂ))*sourceCD ω (us B u)+massC ω (us B u)*sourceC ω (us B u)=
      (us B u:ℂ)^4*residueC ω (us B u):=sourceC_residue ω r
  have M:regMassC ω (us B u)=4*(drift (us B u):ℂ)/(us B u:ℂ)+massC ω (us B u):=regMassC_eq ω r.1
  rw [M];simp only [Complex.real_smul,Pi.pow_apply];unfold uSlopeC uTensorC
  push_cast
  have A:(B.a:ℂ)≠0:=ofReal_ne_zero.mpr (band_a_pos B).ne'
  have c:(u:ℂ)≠0:=ofReal_ne_zero.mpr h.1.ne'
  unfold us at *;push_cast at *
  field_simp [A,c] at H ⊢
  linear_combination src*H
theorem uCanonC_d {ω:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uCanonC ω B src V) ((B.a:ℂ)*ω^2/((black (us B u):ℂ)*(us B u:ℂ)^3)*uTensorC ω B src V u) u:=by
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  have U:=us_d B u
  have F:HasDerivAt (fun x:ℝ=>black (us B x)) (-4*(us B u)^3*B.a) u:=by
    apply ((U.pow 4).const_sub 1).congr_deriv;norm_num <;>ring
  have C:HasDerivAt (fun x:ℝ=>(black (us B x):ℂ)/(us B x:ℂ)^3) _
      u:=F.ofReal_comp.div (U.ofReal_comp.pow 3) (pow_ne_zero _ (ofReal_ne_zero.mpr r.1.ne'))
  apply (C.mul (uSlopeC_d L h)).congr_deriv
  unfold drift massC;push_cast
  try simp only [Pi.pow_apply]
  field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
theorem uTensorC_canonical_d {ω:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensorC ω B src V) ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*uCanonC ω B src V u) u:=by
  apply (uTensorC_d L h).congr_deriv
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  unfold uCanonC;field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
#print axioms uv_rowsC
#print axioms uTensorC_canonical_d
#print axioms uCanonC_d
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

