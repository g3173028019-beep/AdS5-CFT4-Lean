import AdS5CFT4.SUSY.IndexRankTwoMoments
import AdS5CFT4.SUSY.IndexCardyPhysical
/-! Independent finite-rank check at the small equal fugacity on the
balanced physical curve p=q=t³, y₁=y₂=y₃=t². The actual letter rational
function and its plethystic exponent's low polynomial are separated from
the higher powers by exact identities. The projected low jet uses literal
compact Weyl Haar integrals, not a large-N trace basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexSmall
open IndexHaar OneLetter Finset MeasureTheory
open AdS4CFT3.D4FluxIndexHaarProjection
def ff(t:ℂ):ℂ:=f (t^3) (t^3) (fun _=>t^2)
def polyF(t:ℂ):ℂ:=3*t^2-2*t^3-3*t^4+6*t^5-2*t^6
theorem physical_balance(t:ℂ):(t^2)*(t^2)*(t^2)=t^3*t^3:=by ring
theorem rational(t:ℂ):ff t=(3*t^2-2*t^3-3*t^4+2*t^6)/(1-t^3)^2:=by
  unfold ff f numer; simp [Fin.sum_univ_three,pair,pow_two];ring
theorem letter_remainder(t:ℂ)(T:1-t^3≠0):
    ff t-polyF t=t^7*(-6+9*t-2*t^2+3*t^3-6*t^4+2*t^5)/(1-t^3)^2:=by
  rw [rational];unfold polyF;field_simp [T] <;>ring
/-- The first three true winding terms at orders ≤6. -/
def e0(a:ℂ):=3*a
def e1(a:ℂ):= -2*a
def e2(a b:ℂ):= -3*a+3*b/2
def e3(a:ℂ):=6*a
def e4(a b c:ℂ):= -2*a-b+c
def exponentJet(a b c t:ℂ):=
  t^2*(e0 a+t*e1 a+t^2*e2 a b+t^3*e3 a+t^4*e4 a b c)
theorem winding_jet(a b c t:ℂ):
    exponentJet a b c t=a*polyF t+b*(3*t^4-2*t^6)/2+c*(3*t^6)/3:=by
  simp [exponentJet,e0,e1,e2,e3,e4,polyF];ring
def peJet(a b c t:ℂ):ℂ:=1+a*polyF t+b*(3*t^4/2-t^6)+c*t^6+
  a^2*(9*t^4/2-6*t^5-7*t^6)+a*b*(9*t^6/2)+a^3*(9*t^6/2)
theorem exp_cubic_remainder(a b c t:ℂ):
    let E:=exponentJet a b c t
    ∃ r,1+E+E^2/2+E^3/6=peJet a b c t+t^7*r:=by
  dsimp only
  let x:=e0 a
  let y:=e1 a
  let z:=e2 a b
  let v:=e3 a
  let w:=e4 a b c
  let Q:=z+t*v+t^2*w
  let R:=y+t*Q
  let U:=x+t*R
  let D:=2*x*(v+t*w)+2*y*Q+t*Q^2
  refine ⟨D/2+R*(U^2+U*x+x^2)/6,?_⟩
  simp [D,R,U,Q,x,y,z,v,w,exponentJet,peJet,polyF,e0,e1,e2,e3,e4];ring
def basis(i:Fin 7)(x:Tor 2):ℂ:=![1,A x,B x,C3 x,A x^2,A x*B x,A x^3] i
def coefficients(t:ℂ)(i:Fin 7):ℂ:=![1,polyF t,3*t^4/2-t^6,t^6,9*t^4/2-6*t^5-7*t^6,9*t^6/2,9*t^6/2] i
theorem basis_cont(i:Fin 7):Continuous (basis i):=by
  have ha:Continuous A:=IndexCardy.adj_cont 1
  have hb:Continuous B:=IndexCardy.adj_cont 2
  have hc:Continuous C3:=IndexCardy.adj_cont 3
  fin_cases i
  · exact continuous_const
  · exact ha
  · exact hb
  · exact hc
  · exact ha.pow 2
  · exact ha.mul hb
  · exact ha.pow 3
theorem weight_cont:Continuous (density (N:=2)):=by
  simp_rw [show density (N:=2)=fun x=>(2-mode 1 x-mode (-1) x)/2 from funext weyl_two]
  have A:Continuous (mode 1):=cont _
  have B:Continuous (mode (-1)):=cont _
  fun_prop (disch:=assumption)
theorem normalized:project (fun _:Tor 2=>(1:ℂ))=1:=by
  have h:project (mode 0)=1:=by rw [project_mode];norm_num [coeff]
  rwa [show mode 0=(fun _:Tor 2=>(1:ℂ)) from funext zero_mode] at h
theorem basis_moment(i:Fin 7):project (basis i)=(![1,0,1,1,1,-1,1]:Fin 7→ℂ) i:=by
  fin_cases i
  · exact normalized
  · exact singles.1
  · exact singles.2.1
  · exact singles.2.2
  · exact square
  · exact mixed
  · exact cube
theorem true_projected_jet(t:ℂ):
    project (fun x:Tor 2=>peJet (A x) (B x) (C3 x) t)=1+6*t^4-6*t^5-7*t^6:=by
  have E:(fun x:Tor 2=>peJet (A x) (B x) (C3 x) t)=fun x=>∑i:Fin 7,coefficients t i*basis i x:=by
    funext x;simp [peJet,basis,coefficients,Fin.sum_univ_succ];ring
  rw [E];unfold project
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  · change (∑i:Fin 7,∫x,density x*(coefficients t i*basis i x) ∂probability (Fin 2))=_
    have F(i:Fin 7): (∫x,density x*(coefficients t i*basis i x) ∂probability (Fin 2))=
        coefficients t i*project (basis i):=by
      unfold project;rw [←integral_const_mul];congr 1;funext x;ring
    simp_rw [F,basis_moment]
    simp [coefficients,Fin.sum_univ_succ];ring
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact weight_cont.mul (Continuous.const_mul (basis_cont i) _)
#print axioms letter_remainder
#print axioms exp_cubic_remainder
#print axioms true_projected_jet
end AdS5CFT4.SUSY.IndexSmall
