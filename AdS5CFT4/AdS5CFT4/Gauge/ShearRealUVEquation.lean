import AdS5CFT4.Gauge.ShearRealUVData
/-! The bounded logarithmically-subtracted UV solution solves the
original tensor and radial canonical momentum equations, with no
approximation of the true blackening factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def us (B:Band) (u:ℝ):ℝ:=B.a*u
theorem us_d (B:Band) (u:ℝ):HasDerivAt (us B) B.a u:=by
  unfold us
  exact ((hasDerivAt_id' u).const_mul B.a).congr_deriv (mul_one _)
theorem us_pos (B:Band) {u:ℝ} (h:0<u):0<us B u:=mul_pos (band_a_pos B) h
theorem us_interior (B:Band) {u:ℝ} (h:u∈Ioo (0:ℝ) 1):us B u∈Ioo (0:ℝ) 1:=
  ⟨us_pos B h.1,(mul_le_of_le_one_right (band_a_pos B).le h.2.le).trans_lt B.ahi⟩
theorem uv_rows {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (extn V.1) (extn V.2 u) u ∧
    HasDerivAt (extn V.2) (-(B.a:ℂ)^2*src*(residue ω (us B u):ℂ)-5*extn V.2 u/(u:ℂ)
      -(B.a:ℂ)^2*(regMass ω (us B u):ℂ)*extn V.1 u-(B.a:ℂ)*(drift (us B u):ℂ)*extn V.2 u) u:=by
  let x:Seg:=⟨u,h.1.le,h.2.le⟩
  have ev (W:S):extn W u=W x:=ext_val W x
  obtain ⟨N,Q⟩:=physical_rows L.1 L.2 h
  constructor
  · apply N.congr_deriv;rw [ev,ev];simp [uvData]
  · apply Q.congr_deriv;simp only [ev]
    change (src*(uvH ω B x:ℂ)+(0-(4+1))*V.2 x)/(u:ℂ)+(0+(uvCoefC ω B x:ℂ)*V.1 x+(uvCoefD B x:ℂ)*V.2 x)=_
    rw [uvH_eq ω B h.1]
    unfold uvCoefC uvCoefD uvR us;change _=_
    push_cast;field_simp [ofReal_ne_zero.mpr h.1.ne'] <;>ring
def uTensor (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    src*(source ω (us B u):ℂ)+(us B u:ℂ)^4*extn V.1 u
def uSlope (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    src*(sourceD ω (us B u):ℂ)+4*((us B u:ℂ)^3*extn V.1 u)+(us B u:ℂ)^4*extn V.2 u/(B.a:ℂ)
def uCanon (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
    (black (us B u):ℂ)/(us B u:ℂ)^3*uSlope ω B src V u
theorem uTensor_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensor ω B src V) ((B.a:ℂ)*uSlope ω B src V u) u:=by
  have r:=us_pos B h.1
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=((source_d ω r).comp u (us_d B u)).ofReal_comp
  apply ((D.const_mul src).add ((U.pow 4).mul (uv_rows L h).1)).congr_deriv
  unfold uSlope;push_cast;simp only [Pi.pow_apply,OfNat.ofNat]
  field_simp [ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem uSlope_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uSlope ω B src V) ((B.a:ℂ)*(-((drift (us B u):ℂ)-3/(us B u:ℂ))*uSlope ω B src V u-(mass ω (us B u):ℂ)*uTensor ω B src V u)) u:=by
  have r:=us_interior B h
  have U:HasDerivAt (fun x:ℝ=>(us B x:ℂ)) (B.a:ℂ) u:=(us_d B u).ofReal_comp
  have D:=((sourceDD_d ω r.1).comp u (us_d B u)).ofReal_comp
  obtain ⟨N,Z⟩:=uv_rows L h
  apply (((D.const_mul src).add (((U.pow 3).mul N).const_mul 4)).add (((U.pow 4).mul Z).div_const (B.a:ℂ))).congr_deriv
  have H:(sourceDD ω (us B u):ℂ)+(↑(drift (us B u))-3/(us B u:ℂ))*(sourceD ω (us B u):ℂ)+(mass ω (us B u):ℂ)*(source ω (us B u):ℂ)=
      (us B u:ℂ)^4*(residue ω (us B u):ℂ):=by exact_mod_cast source_residue ω r
  have M:(regMass ω (us B u):ℂ)=4*(drift (us B u):ℂ)/(us B u:ℂ)+(mass ω (us B u):ℂ):=by exact_mod_cast regMass_eq ω r.1
  rw [M];simp only [Pi.pow_apply];unfold uSlope uTensor
  push_cast
  have A:(B.a:ℂ)≠0:=ofReal_ne_zero.mpr (band_a_pos B).ne'
  have c:(u:ℂ)≠0:=ofReal_ne_zero.mpr h.1.ne'
  unfold us at *;push_cast at *
  field_simp [A,c] at H ⊢
  linear_combination src*H
theorem uCanon_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uCanon ω B src V) (-(B.a:ℂ)*(ω:ℂ)^2/((black (us B u):ℂ)*(us B u:ℂ)^3)*uTensor ω B src V u) u:=by
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  have U:=us_d B u
  have F:HasDerivAt (fun x:ℝ=>black (us B x)) (-4*(us B u)^3*B.a) u:=by
    apply ((U.pow 4).const_sub 1).congr_deriv;norm_num <;>ring
  have C:HasDerivAt (fun x:ℝ=>(black (us B x):ℂ)/(us B x:ℂ)^3) _
      u:=F.ofReal_comp.div (U.ofReal_comp.pow 3) (pow_ne_zero _ (ofReal_ne_zero.mpr r.1.ne'))
  apply (C.mul (uSlope_d L h)).congr_deriv
  unfold drift mass;push_cast
  try simp only [Pi.pow_apply]
  field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
theorem uTensor_canonical_d {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V)
    {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (uTensor ω B src V) ((B.a:ℂ)*(us B u:ℂ)^3/(black (us B u):ℂ)*uCanon ω B src V u) u:=by
  apply (uTensor_d L h).congr_deriv
  have r:=us_interior B h
  have f:0<black (us B u):=bpos ⟨r.1.le,r.2⟩
  unfold uCanon;field_simp [ofReal_ne_zero.mpr r.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
#print axioms uv_rows
#print axioms uTensor_canonical_d
#print axioms uCanon_d
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

