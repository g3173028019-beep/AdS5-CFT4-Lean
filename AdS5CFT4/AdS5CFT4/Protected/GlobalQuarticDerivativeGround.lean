import AdS5CFT4.Protected.GlobalQuarticEnergy
/-! Selected four-derivative scalar effective contact at Δ=2 on
global AdS5. Actual ground KG mode, Lorentzian inverse metric and
normal-ordered Fock word readout. First-order Legendre transform
H1=-L1 evaluated on unperturbed velocities is physical input.
No full IIB vertex or degenerate multi-species eigenvalue claim. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open Real MeasureTheory Finset AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open scoped Interval

lemma bf_ground (L x:ℝ):normalizedMode L 2 x=sqrt (normFactor L 2)*(1-x):=by
 unfold normalizedMode
 rw [literal_ground_power (by norm_num:2≤(2:ℝ))]
 norm_num
lemma bf_ground_jet(L x:ℝ):deriv (normalizedMode L 2) x= -sqrt (normFactor L 2):=by
 rw [show normalizedMode L 2=(fun t=>sqrt (normFactor L 2)*(1-t)) from funext (bf_ground L)]
 have H:=((hasDerivAt_id' x).const_sub 1).const_mul (sqrt (normFactor L 2))
 simpa using H.deriv

/-- A,B denote the creator and annihilator normal-order symbols.
The minus on the time term is the actual I² of the temporal
positive/negative frequency derivatives. Angular ground derivatives
vanish. The original g^{tt}, g^{xx} produce the cross weight 2x−1. -/
theorem actual_derivative_symbol {L x:ℝ}(hL:0<L)(A B:ℝ):
 -inverseDiag L x 0*4*normalizedMode L 2 x^2*(A-B)^2+
 inverseDiag L x 1*(deriv (normalizedMode L 2) x)^2*(A+B)^2=
 (4/L^2)*normalizedMode L 2 x^2*(A^2+B^2+2*(2*x-1)*A*B):=by
 rw [bf_ground_jet,bf_ground]
 unfold inverseDiag
 norm_num
 field_simp [hL.ne']
 ring

def pairCoeff(x:ℝ)(k:Fin 3):ℝ:=if k=1 then 2*(2*x-1) else 1
def derivativeFourth(x:ℝ)(f:State):State:=fun m=>
 ∑i:Fin 3,∑j:Fin 3,pairCoeff x i*pairCoeff x j*normalWord (i.val+j.val) f m

lemma two_quantum_derivative_read(x:ℝ):
 read 2 (derivativeFourth x (basis 2))=4+8*(2*x-1)^2:=by
 rw [actual_read]
 unfold derivativeFourth
 have H:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
 norm_num [pairCoeff,normalWord,Function.iterate_succ_apply',basis,a,ad,Fin.sum_univ_three,H]
 ring

lemma original_weighted_beta:
 (∫x in (0:ℝ)..1,x*(1-x)*(4+8*(2*x-1)^2))=14/15:=by
 let F:=fun t:ℝ=>6*t^2-(44/3)*t^3+16*t^4-(32/5)*t^5
 have H(t:ℝ):HasDerivAt F (t*(1-t)*(4+8*(2*t-1)^2)) t:=by
   have D:=((((hasDerivAt_pow 2 t).const_mul 6).sub ((hasDerivAt_pow 3 t).const_mul (44/3))).add
      ((hasDerivAt_pow 4 t).const_mul 16)).sub ((hasDerivAt_pow 5 t).const_mul (32/5))
   convert D using 1 <;>ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>H x) (by apply Continuous.intervalIntegrable;fun_prop)]
 norm_num [F]

/-- Genuine measured invariant integral of the normal-ordered
four-derivative vertex in the selected normalized two-quantum state. -/
def derivativeContact(L:ℝ):ℝ:=area3.real Set.univ*
 (∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L 2 x^4*(4/L^2)^2*
 read 2 (derivativeFourth x (basis 2)))

theorem measured_derivative_contact {L:ℝ}(hL:0<L):
 derivativeContact L=56/(15*π^2*L^5):=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L 2 x^4*(4/L^2)^2*
     read 2 (derivativeFourth x (basis 2)))=
   ((L^5/2)*(normFactor L 2)^2*(4/L^2)^2)*(∫x in (0:ℝ)..1,x*(1-x)*(4+8*(2*x-1)^2)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only
    rw [true_quartic_integrand hL (by norm_num:2≤(2:ℝ)) hx.1 hx.2,two_quantum_derivative_read]
    norm_num
    ring
 unfold derivativeContact
 rw [E,original_weighted_beta,actual_norm_factor hL (by norm_num:2≤(2:ℝ)),unit3_area]
 field_simp [hL.ne',Real.pi_ne_zero]
 ring

/-- H_1=g(∇φ·∇φ)^2/4! in the stated selected convention
(equivalently the opposite coefficient in L_1). -/
theorem selected_derivative_shift {L:ℝ}(hL:0<L)(g:ℝ):
 g/24*derivativeContact L=7*g/(45*π^2*L^5):=by
 rw [measured_derivative_contact hL]
 ring

#print axioms actual_derivative_symbol
#print axioms two_quantum_derivative_read
#print axioms selected_derivative_shift
end AdS5CFT4.Protected.GlobalQuartic
