import AdS5CFT4.Moduli.D3FullBlackArea
/-! Spatial Brown–York/Hamiltonian charge in the asymptotically
flat full D3 geometry, using a flat comparison with equal
induced spatial metric at each cutoff. The physical time is
the asymptotically unit Minkowski time. Use the genuine
radial unit normal and actual eight tangential metric jets.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp VolumeWarp.BlackDiag Localized Ix Finset
open scoped BigOperators
def tangentTrace(S:ℝ→V)(z:ℝ)(i:Ix):ℝ:=
  invDg (S z) i i*deriv (fun t=>gDg (S t) i i) z
theorem true_tangent_trace {S D:ℝ→V}{z:ℝ}
    (ds:∀i,HasDerivAt (fun t=>S t i) (D z i) z)(i:Ix):
    tangentTrace S z i=2*D z i:=by
  unfold tangentTrace
  rw [(actual_diag_jet ds i i).deriv]
  unfold invDg dMetric
  simp only [if_pos rfl,if_true]
  calc _=2*(sig i*sig i)*D z i:=by field_simp [(Epos _).ne'] <;>ring
    _=_:=by rw [sig_sq,mul_one]
def actualK(L C B z:ℝ):ℝ:=
  ((∑i:Fin 3,tangentTrace (directWarp L C B) z (x i.succ))+
    ∑i:Fin 5,tangentTrace (directWarp L C B) z (s i))/
      (2*sqrt (E (directWarp L C B z r)))
def referenceRadius(C z:ℝ):ℝ:=z*sqrt (sqrt (H C z))
def referenceK(C z:ℝ):ℝ:=5/referenceRadius C z
/-- Flat reference whose frozen overall flat scale matches the
three coordinate directions, and whose round sphere has the
actual induced radius at the cutoff. Its normal derivatives
are zero on the flat directions and dρ(ρ²) on the sphere. -/
def refWarp(W ρ:ℝ):V:=fun i=>match i with
  | s _=>log ρ
  | x _=> -log W/2
  | r=>0
theorem ref_sphere_jet {W ρ:ℝ}(hp:0<ρ)(i:Fin 5):
    HasDerivAt (fun t=>gDg (refWarp W t) (s i) (s i)) (2*ρ) ρ:=by
  have h:HasDerivAt (fun t=>log t) (1/ρ) ρ:=by simpa [id_eq] using (hasDerivAt_id ρ).log hp.ne'
  have j:HasDerivAt (fun t=>E (log t)) _ ρ:=E_jet h
  simp only [gDg,if_true,sig,refWarp,one_mul]
  apply j.congr_deriv
  rw [show E (log ρ)=ρ^2 by unfold E;rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log hp]]
  field_simp [hp.ne'] <;>ring
theorem ref_curvature {W ρ:ℝ}(hp:0<ρ):
    ((∑i:Fin 3,tangentTrace (refWarp W) ρ (x i.succ))+
      ∑i:Fin 5,tangentTrace (refWarp W) ρ (s i))/2=5/ρ:=by
  have X(i:Fin 3):tangentTrace (refWarp W) ρ (x i.succ)=0:=by
    unfold tangentTrace
    have e:(fun t=>gDg (refWarp W t) (x i.succ) (x i.succ))=(fun _=>gDg (refWarp W ρ) (x i.succ) (x i.succ)):=rfl
    rw [e,deriv_const];ring
  have S(i:Fin 5):tangentTrace (refWarp W) ρ (s i)=2/ρ:=by
    unfold tangentTrace
    rw [(ref_sphere_jet hp i).deriv]
    simp only [invDg,if_pos rfl,if_true,sig,refWarp]
    rw [show E (log ρ)=ρ^2 by unfold E;rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log hp]]
    field_simp [hp.ne'] <;>ring
  simp only [X,S]
  norm_num [Fin.sum_univ_succ]
  ring
theorem reference_matching {C z:ℝ}(Cp:0<C)(zp:0<z):
    (∑i:Fin 3,tangentTrace (refWarp (sqrt (H C z))) (referenceRadius C z) (x i.succ)+
      ∑i:Fin 5,tangentTrace (refWarp (sqrt (H C z))) (referenceRadius C z) (s i))/2=referenceK C z:=by
  exact ref_curvature (by unfold referenceRadius;positivity [Hpos Cp zp])
theorem matched_ref_space {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(b:B<z^4)(i:Fin 3):
    gDg (refWarp (sqrt (H C z)) (referenceRadius C z)) (x i.succ) (x i.succ)=
      gDg (directWarp L C B z) (x i.succ) (x i.succ):=by
  unfold gDg
  simp only [if_pos rfl,if_true,refWarp]
  rw [external_E_exact lp Cp zp b i.succ,if_neg (Fin.succ_ne_zero i),mul_one]
  have wp:=sqrt_pos.mpr (Hpos Cp zp)
  rw [show E (-log (sqrt (H C z))/2)=(sqrt (H C z))⁻¹ by
    unfold E
    rw [show 2*(-log (sqrt (H C z))/2)= -log (sqrt (H C z)) by ring,exp_neg,exp_log wp]]
theorem matched_ref_sphere {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(i:Fin 5):
    gDg (refWarp (sqrt (H C z)) (referenceRadius C z)) (s i) (s i)=
      gDg (directWarp L C B z) (s i) (s i):=by
  unfold gDg
  simp only [if_pos rfl,if_true,refWarp,sig,one_mul]
  rw [sphere_E_exact lp Cp zp i]
  have rp:0<referenceRadius C z:=by unfold referenceRadius;positivity [Hpos Cp zp]
  unfold E
  rw [show exp (2*log (referenceRadius C z))=(referenceRadius C z)^2 by
    rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_natCast_mul,exp_log rp]]
  unfold referenceRadius
  rw [mul_pow,sq_sqrt (sqrt_nonneg _)]
theorem actual_Kformula {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(b:B<z^4):
    actualK L C B z=(5/z-2*p C z)*sqrt (blackf B z)/sqrt (sqrt (H C z)):=by
  unfold actualK
  simp only [true_tangent_trace (fun i=>direct_warp_jet lp Cp zp b i),directD]
  norm_num [Fin.sum_univ_succ]
  rw [radial_E_exact lp Cp zp b,sqrt_div (sqrt_nonneg _)]
  field_simp [zp.ne',(sqrt_pos.mpr (blackf_pos zp b)).ne',
    (sqrt_pos.mpr (sqrt_pos.mpr (Hpos Cp zp))).ne'] <;>ring
def lapseTime(L C B z:ℝ):ℝ:=sqrt (-gDg (directWarp L C B z) (x 0) (x 0))
theorem actual_time_redshift {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(b:B<z^4):
    lapseTime L C B z=sqrt (blackf B z)/sqrt (sqrt (H C z)):=by
  unfold lapseTime gDg
  simp only [if_pos rfl,if_true,sig,eta,one_mul,neg_mul,neg_neg]
  rw [external_E_exact lp Cp zp b 0]
  simp only [if_pos rfl,if_true]
  have e:(sqrt (H C z))⁻¹*blackf B z=blackf B z/sqrt (H C z):=by ring
  rw [e,sqrt_div (blackf_pos zp b).le]
def cutoffEnergy(G L C B z:ℝ):ℝ:=
    π^3/(8*π*G)*areaDensity C z*(referenceK C z-actualK L C B z)*lapseTime L C B z
theorem actual_cutoff_energy {G L C B z:ℝ}(Gp:0<G)(lp:0<L)(Cp:0<C)(zp:0<z)(b:B<z^4):
    cutoffEnergy G L C B z=
      π^2/(8*G)*z^4*sqrt (blackf B z)*
        (5*(1-sqrt (blackf B z))+2*z*p C z*sqrt (blackf B z)):=by
  unfold cutoffEnergy referenceK referenceRadius
  rw [actual_area_density Cp zp,actual_Kformula lp Cp zp b,actual_time_redshift lp Cp zp b]
  let w:=sqrt (H C z)
  let v:=sqrt (blackf B z)
  have ww:0<w:=sqrt_pos.mpr (Hpos Cp zp)
  have wp:0<sqrt w:=sqrt_pos.mpr ww
  change π^3/(8*π*G)*(z^5*w)*(5/(z*sqrt w)-(5/z-2*p C z)*v/sqrt w)*(v/sqrt w)=
    π^2/(8*G)*z^4*v*(5*(1-v)+2*z*p C z*v)
  calc
    _=(π^2/(8*G)*z^4*v*(5*(1-v)+2*z*p C z*v))*(w/(sqrt w)^2):=by
      field_simp [Gp.ne',pi_pos.ne',wp.ne',zp.ne'] <;>ring
    _=_:=by rw [sq_sqrt ww.le,div_self ww.ne',mul_one]
#print axioms ref_curvature
#print axioms actual_Kformula
#print axioms actual_cutoff_energy
end AdS5CFT4.Moduli.FullBlackD3
