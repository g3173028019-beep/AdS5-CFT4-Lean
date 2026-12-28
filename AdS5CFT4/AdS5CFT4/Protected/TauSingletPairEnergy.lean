import AdS5CFT4.Protected.TauDiskQuartic
import AdS5CFT4.Protected.GlobalGravityUnequalGround
import AdS5CFT4.Protected.GlobalQuarticFock
noncomputable section
namespace AdS5CFT4.Protected.TauSingletPair
open Real MeasureTheory Matrix
open AdS5CFT4.Protected.Tau AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Protected.GlobalCoulomb
open AdS5CFT4.Protected.GlobalGravityUnequal (beta_nat binding actual_binding weight)
open AdS5CFT4.Protected.GlobalQuartic
open scoped Interval Classical ComplexConjugate
/-- Canonical complex scalar Ψ = √(P/2)(x+iy) on original Cayley
5d action, P=L³/(16πG5), L=1. -/
def scale(P:ℝ):ℝ:=sqrt (2/P)
lemma scale_sq{P:ℝ}(hP:0<P):(scale P)^2=2/P:=Real.sq_sqrt (by positivity)
theorem true_canonical_quad{P:ℝ}(hP:0<P){n:ℕ}(g:Metric n)(p q:Jet n):P*quadratic g (scale P • p) (scale P • q)= -kinetic g p q:=by
 unfold quadratic;rw [homogeneous_kinetic,scale_sq hP];field_simp [hP.ne'] <;>ring
theorem true_canonical_quartic{P:ℝ}(hP:0<P){n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):
 -P*quartic g (scale P*x) (scale P*y) (scale P • p) (scale P • q)=(x^2+y^2)*kinetic g p q/P:=by
 unfold quartic;rw [homogeneous_kinetic,mul_pow,mul_pow,scale_sq hP];field_simp [hP.ne'] <;>ring
def amp2:ℝ:=3/(2*π^2)
def mode(x:ℝ):ℝ:=sqrt amp2*(1-x)^2
lemma ampPos:0<amp2:=by unfold amp2;positivity
lemma modeSq(x:ℝ):mode x^2=amp2*(1-x)^4:=by unfold mode;rw [mul_pow,Real.sq_sqrt ampPos.le];ring
lemma radialJet(x:ℝ):HasDerivAt mode (-2*sqrt amp2*(1-x)) x:=by
 convert (((hasDerivAt_id' x).const_sub 1).pow 2).const_mul (sqrt amp2) using 1
 · funext y;unfold mode;simp only [Pi.pow_apply] <;>ring
 · ring
def field(t x:ℝ):ℂ:=(mode x:ℂ)*Complex.exp (-(4:ℂ)*Complex.I*(t:ℂ))
lemma timeJet(x:ℝ):HasDerivAt (fun t=>field t x) (-(4:ℂ)*Complex.I*(mode x:ℂ)) 0:=by
 have H:=((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).const_mul (-(4:ℂ)*Complex.I)).cexp
 convert H.const_mul (mode x:ℂ) using 1
 · funext t;unfold field;simp [Complex.ofRealCLM_apply] <;>ring
 · simp;ring
lemma kg_mode(x:ℝ):mode x=ground 1 2 x:=by
 unfold mode ground groundNorm amp2 angularArea
 norm_num [Real.rpow_two,Real.rpow_natCast]
theorem actual_KG_norm:(∫x in (0:ℝ)..1,2*4*angularArea*(-(dens 1 x*inv 1 x 0 0))*mode x^2)=1:=by
 calc
   _=(∫x in (0:ℝ)..1,rho 2 x):=by
     apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
     intro x hx
     change 2*4*angularArea*(-(dens 1 x*GlobalCoulomb.inv 1 x 0 0))*mode x^2=rho 2 x
     rw [kg_mode]
     simpa [source,show (2:ℝ)+2=4 by norm_num] using actual_KG_charge (L:=1) (x:=x) (by norm_num) hx.1 hx.2 2
   _=1:=unit_charge 2
def jet(x:ℝ):Fin 5→ℂ:=![-(4:ℂ)*Complex.I*(mode x:ℂ),((deriv mode x:ℝ):ℂ),0,0,0]
def jetK(x:ℝ):ℝ:=jetPair (fun i j=>inv 1 x i j) (jet x)
theorem actual_K(x:ℝ)(hx:0<x)(h1:x<1):jetK x=16*(2*x-1)*mode x^2:=by
 unfold jetK jetPair contract
 norm_num [jet,reJet,imJet,GlobalCoulomb.inv,GlobalCoulomb.diagonal,Matrix.diagonal_apply,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
 rw [(radialJet x).deriv]
 unfold mode
 ring_nf <;> rw [Real.sq_sqrt ampPos.le] <;>
 field_simp [hx.ne',show 1-x≠0 by linarith] <;>ring
def density(x:ℝ):ℝ:=angularArea*dens 1 x*mode x^2*jetK x
theorem density_read(x:ℝ)(hx:0<x)(h1:x<1):density x=36/π^2*(x*(1-x)^5*(2*x-1)):=by
 rw [density,actual_K x hx h1,modeSq]
 unfold angularArea dens amp2
 field_simp [Real.pi_ne_zero,show 1-x≠0 by linarith] <;>ring
lemma actual_contact:(∫x in (0:ℝ)..1,density x)= -3/(7*π^2):=by
 have E:(∫x in (0:ℝ)..1,density x)=(36/π^2)*(∫x in (0:ℝ)..1,x*(1-x)^5-2*(x*(1-x)^6)):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro x hx;rw [density_read x hx.1 hx.2];ring
 rw [E,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,beta_nat 5,beta_nat 6]
 norm_num;field_simp [Real.pi_ne_zero] <;>ring
/-- Actual a†²a² word for same complex charge pair. -/
theorem pair_read:read 2 (normalWord 2 (basis 2))=2:=by
 rw [actual_read]
 have E:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
 norm_num [normalWord,Function.iterate_succ_apply',basis,a,ad,E]
def P5(N:ℝ):ℝ:=N^2/(8*π^2)
def sigmaPair(N:ℝ):ℝ:=read 2 (normalWord 2 (basis 2))*(∫x in (0:ℝ)..1,density x)/P5 N
def gravityPair(N:ℝ):ℝ:=binding (1/(2*P5 N)) 1 1
/-- Actual spherical cross bilinear constraint readout; same
coefficient multiplies a†²a²/2 in selected normal-order Hamiltonian. -/
theorem sigma_read{N:ℝ}(hN:N≠0):sigmaPair N= -48/(7*N^2):=by rw [sigmaPair,pair_read,actual_contact];unfold P5;field_simp [hN,Real.pi_ne_zero] <;>ring
theorem gravity_read{N:ℝ}(hN:N≠0):gravityPair N= -64/(7*N^2):=by unfold gravityPair;rw [actual_binding];norm_num [weight];unfold P5 angularArea;field_simp [hN,Real.pi_ne_zero] <;>ring
theorem full_selected_pair{N:ℝ}(hN:N≠0):sigmaPair N+gravityPair N= -16/N^2:=by rw [sigma_read hN,gravity_read hN];ring
/-- Original historical rotating tau disk measured ω₂=-2/3,
charge2 from unit normalization. -/
def charge2(N:ℝ):ℝ:=P5 N/(2*amp2)
theorem charge_binding(N:ℝ):charge2 N=N^2/24:=by unfold charge2 P5 amp2;field_simp [Real.pi_ne_zero] <;>ring
theorem independent_classical(N:ℝ)(hN:N≠0):((-(2:ℝ)/3)/charge2 N)=sigmaPair N+gravityPair N:=by rw [charge_binding,full_selected_pair hN];field_simp [hN] <;>ring
/-- Historical CFT residue gammaSG(0)=-4, leading tree c=N²/4
provided as input, not reconstructed from this numerical equality. -/
theorem independent_CFT(N:ℝ)(hN:N≠0):(-24/((0:ℝ)+1)/((0:ℝ)+6))/(N^2/4)=sigmaPair N+gravityPair N:=by rw [full_selected_pair hN];field_simp [hN] <;>ring
#print axioms true_canonical_quad
#print axioms true_canonical_quartic
#print axioms actual_KG_norm
#print axioms actual_contact
#print axioms pair_read
#print axioms full_selected_pair
#print axioms independent_classical
#print axioms independent_CFT
end AdS5CFT4.Protected.TauSingletPair
