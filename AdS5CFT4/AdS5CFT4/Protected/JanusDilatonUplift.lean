import AdS5CFT4.Protected.JanusDilatonSolution
import AdS5CFT4.Moduli.D3IIBBackground

/-! Fixed-round-S5, zero-three-form IIB readout of the pure dilaton
Janus. In the external chart, x₄ is the proper radial coordinate
and x₃>0 the AdS4 slice height. The actual volume determinant gives
the closed external top form; the magnetic sphere form and its
canonical source are the same as the independently proved D3
throat rather than a new flux fitted to Janus. The product
Einstein-dilaton truncation is explicit; this is not a half-BPS
IIB Janus solution with additional form fluxes. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open AdS5CFT4.Moduli.IIB AdS5CFT4.Moduli.IIB.RR
open AdS5CFT4.Moduli.RGWall Real Matrix
open scoped BigOperators
def chartMetric(A z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal (fun i=>if i=4 then 1 else if i=0 then -exp (2*A)/z^2 else exp (2*A)/z^2)
def density(A:ℝ→ℝ)(x:FChart):ℝ:=exp (4*A (x 4))/(x 3)^4
theorem actual_volume (A z:ℝ)(hz:0<z):
    sqrt |(chartMetric A z).det|=exp (4*A)/z^4:=by
  have D:(chartMetric A z).det=-(exp (2*A)/z^2)^4:=by
    unfold chartMetric
    rw [det_diagonal]
    norm_num [Fin.prod_univ_succ] <;>ring
  rw [D,abs_neg,abs_of_nonneg (by positivity)]
  have F:exp (4*A)/z^4=(exp (2*A)/z^2)^2:=by
    rw [div_pow,show (z^2)^2=z^4 by ring,pow_two (exp (2*A)),←exp_add,show 2*A+2*A=4*A by ring]
  rw [F]
  rw [show (exp (2*A)/z^2)^4=((exp (2*A)/z^2)^2)^2 by ring,Real.sqrt_sq (by positivity)]
theorem original_local_form_closed (A:ℝ→ℝ){x:PChart}(hz:0<x.1 3)
    (h:DifferentiableAt ℝ A (x.1 4)):
    extDeriv (localF5 4 (density A) (stereographicDensity 1)) x=0:=by
  apply RR_bianchi
  · unfold density
    have H:DifferentiableAt ℝ (fun x:FChart=>A (x 4)) x.1:=h.comp x.1 (differentiableAt_apply (𝕜:=ℝ) (4:Fin 5) x.1)
    fun_prop (disch:=exact pow_ne_zero _ hz.ne')
  · unfold stereographicDensity;fun_prop (disch:=positivity)
theorem actual_solution_flux (B:Branch){x:PChart}(hz:0<x.1 3):
    extDeriv (localF5 4 (density B.A) (stereographicDensity 1)) x=0:=
  original_local_form_closed B.A hz (B.A_jet (x.1 4)).differentiableAt
theorem actual_frame_selfdual : HodgePair (F5 4) (F5 4):=star_selfdual _
theorem external_flux_row (i j:Fin 5):
    RRstress 4 (join (.inl i)) (join (.inl j))= -4*AdS5CFT4.Moduli.IIB.flat5 i j:=by
  rw [left_src];norm_num
theorem internal_flux_row (i j:Fin 5):
    RRstress 4 (join (.inr i)) (join (.inr j))=4*(if i=j then 1 else 0):=by
  rw [right_src];norm_num
#print axioms actual_volume
#print axioms actual_solution_flux
#print axioms actual_frame_selfdual
end AdS5CFT4.Protected.DilatonJanus
