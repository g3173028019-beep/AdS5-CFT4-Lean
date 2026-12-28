import AdS5CFT4.Protected.GlobalExcitedAmbientBinding
import AdS5CFT4.Protected.GlobalExcitedSpectrum
/-! Second-quantized raising of the normalized two-particle ground
by the actual scalar conformal trace P_aP_a. The one-particle
coefficients are fixed by the preceding ambient isometry and KG
amplitudes. The full raising maps may contain other one-particle
modes: use an arbitrary polynomial carrier for their Leibniz
action before taking the actual singlet sum. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Complex MvPolynomial Finset
open scoped Classical

def firstRaise(Δ:ℝ):ℝ:=sqrt (2*Δ)
def traceRaise(Δ:ℝ):ℝ:= -4*sqrt (2*Δ*(Δ-1))

theorem actual_leibniz_trace_raise{ι:Type*}[DecidableEq ι](D:Fin 4→MvPolynomial ι ℂ→MvPolynomial ι ℂ)
 (addLaw:∀a F G,D a (F+G)=D a F+D a G)
 (productLaw:∀a F G,D a (F*G)=D a F*G+F*D a G)
 (scalarLaw:∀a c F,D a (C c*F)=C c*D a F)
 (o r:ι)(vec:Fin 4→ι)(Δ:ℝ)
 (first:∀a,D a (X o)=C (firstRaise Δ:ℂ)*X (vec a))
 (second:(∑a:Fin 4,D a (D a (X o)))=C (traceRaise Δ:ℂ)*X r):
 (∑a:Fin 4,D a (D a (C (((sqrt 2)⁻¹:ℝ):ℂ)*X o^2)))=
 C ((2*((sqrt 2)⁻¹):ℝ):ℂ)*(C (traceRaise Δ:ℂ)*(X o*X r)+
   C ((firstRaise Δ:ℂ)^2)*(∑a:Fin 4,X (vec a)^2)):=by
 have E(a:Fin 4):D a (D a (C (((sqrt 2)⁻¹:ℝ):ℂ)*X o^2))=
  C ((2*((sqrt 2)⁻¹):ℝ):ℂ)*(X o*D a (D a (X o))+
    C ((firstRaise Δ:ℂ)^2)*X (vec a)^2):=by
   rw [pow_two,scalarLaw,scalarLaw,productLaw,addLaw,productLaw,productLaw]
   -- The first derivative is substituted only in the two middle terms;
   -- the second derivative remains the actual one-particle trace input.
   have H:D a (X o)*D a (X o)=C ((firstRaise Δ:ℂ)^2)*X (vec a)^2:=by
     rw [first];simp only [pow_two,map_mul];ring
   rw [H]
   push_cast
   simp only [map_mul,map_ofNat]
   ring
 simp_rw [E,←mul_sum,sum_add_distrib,←mul_sum,second]
 ring

def groundTraceState(Δ:ℝ):P6:=
 C ((2*((sqrt 2)⁻¹):ℝ):ℂ)*(C (traceRaise Δ:ℂ)*AState+C ((firstRaise Δ:ℂ)^2)*rawB)
def vectorState(v:Fin 2→ℝ):P6:=C (v 0:ℂ)*AState+C (v 1:ℂ)*BState

theorem actual_descendant_vector{Δ:ℝ}(hΔ:2≤Δ):
 groundTraceState Δ=C ((8*sqrt Δ:ℝ):ℂ)*vectorState (descVector Δ):=by
 have A:0≤Δ:=by linarith
 have B:0≤Δ-1:=by linarith
 have K:sqrt (2*Δ*(Δ-1))=sqrt 2*sqrt Δ*sqrt (Δ-1):=by
  rw [sqrt_mul (by positivity),sqrt_mul (by norm_num : 0≤(2:ℝ))]
 have J:sqrt 8=2*sqrt 2:=by rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
 have F:(firstRaise Δ)^2=2*Δ:=sq_sqrt (by positivity)
 have Q:sqrt (2:ℝ)≠0:=by positivity
 have S:sqrt (8:ℝ)≠0:=by positivity
 have G:rawB=C (sqrt 8:ℂ)*BState:=by
   unfold BState
   rw [←mul_assoc,←map_mul,←Complex.ofReal_mul,mul_inv_cancel₀ S,Complex.ofReal_one,map_one,one_mul]
 have E:(2*(sqrt 2)⁻¹)*traceRaise Δ=(8*sqrt Δ)*(-sqrt (Δ-1)):=by
   unfold traceRaise
   rw [K]
   field_simp [Q] <;> ring
 have T:(2*(sqrt 2)⁻¹)*(firstRaise Δ)^2*sqrt 8=(8*sqrt Δ)*sqrt Δ:=by
   rw [F,J]
   field_simp [Q]
   rw [sq_sqrt A] <;> ring
 have Ec:((2*(sqrt 2)⁻¹:ℝ):ℂ)*(traceRaise Δ:ℂ)=((8*sqrt Δ:ℝ):ℂ)*((-sqrt (Δ-1):ℝ):ℂ):=by exact_mod_cast E
 have Tc:((2*(sqrt 2)⁻¹:ℝ):ℂ)*(firstRaise Δ:ℂ)^2*(sqrt 8:ℂ)=((8*sqrt Δ:ℝ):ℂ)*(sqrt Δ:ℂ):=by exact_mod_cast T
 unfold groundTraceState vectorState descVector
 rw [G,mul_add,mul_add]
 simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 have HA:C ((2*(sqrt 2)⁻¹:ℝ):ℂ)*(C (traceRaise Δ:ℂ)*AState)=
   C ((8*sqrt Δ:ℝ):ℂ)*(C ((-sqrt (Δ-1):ℝ):ℂ)*AState):=by
   rw [←mul_assoc,←mul_assoc,←map_mul,←map_mul,Ec]
 have HB:C ((2*(sqrt 2)⁻¹:ℝ):ℂ)*(C ((firstRaise Δ:ℂ)^2)*(C (sqrt 8:ℂ)*BState))=
   C ((8*sqrt Δ:ℝ):ℂ)*(C (sqrt Δ:ℂ)*BState):=by
   simp only [←mul_assoc,←map_mul,Tc]
 exact congrArg₂ (·+·) HA HB

#print axioms actual_leibniz_trace_raise
#print axioms actual_descendant_vector
end AdS5CFT4.Protected.GlobalQuartic.Excited
