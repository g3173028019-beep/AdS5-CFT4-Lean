import AdS5CFT4.Moduli.SU2MonopoleColor
/-! Independent SU(2) hedgehog radial tensor algebra with the
Hermitian physical −i bracket identified with the color cross product.
The actual Cartesian derivative bridge is separate. For the orientation
chosen here the BPS equation is B=−DΦ (negative magnetic charge). -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)

def aForm(n:Vec)(f:ℝ)(i:Fin 3):Vec:=fun a=>f*cross (basis i) n a
def nJet(n:Vec)(r:ℝ)(i:Fin 3):Vec:=fun a=>(δ i a-n i*n a)/r
def aJet(n:Vec)(f fp r:ℝ)(i j:Fin 3):Vec:=fun a=>
  fp*n i*cross (basis j) n a+f*cross (basis j) (nJet n r i) a
def fJet(n:Vec)(f fp r:ℝ)(i j:Fin 3):Vec:=fun a=>
  aJet n f fp r i j a-aJet n f fp r j i a+cross (aForm n f i) (aForm n f j) a
def bJet(n:Vec)(f fp r:ℝ):Fin 3→Vec:=![fJet n f fp r 1 2,fJet n f fp r 2 0,fJet n f fp r 0 1]
def scalarJet(n:Vec)(H Hp r:ℝ)(i:Fin 3):Vec:=fun a=>Hp*n i*n a+H*nJet n r i a
def covJet(n:Vec)(f H Hp r:ℝ)(i:Fin 3):Vec:=fun a=>
  scalarJet n H Hp r i a+cross (aForm n f i) (fun b=>H*n b) a

theorem raw_magnetic(n:Vec)(f fp r:ℝ)(i a:Fin 3):
    bJet n f fp r i a= -2*f/r*δ i a+(fp-f/r)*(n i*n a-δ i a*AdS5CFT4.Moduli.D3BornInfeld.sq n)+f^2*n i*n a:=by
  fin_cases i<;>fin_cases a<;>norm_num [bJet,fJet,aJet,aForm,nJet,cross,basis,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,dot]<;>ring
theorem raw_covariant(n:Vec)(f H Hp r:ℝ)(i a:Fin 3):
    covJet n f H Hp r i a=Hp*n i*n a+H/r*(δ i a-n i*n a)+f*H*(n i*n a-δ i a*AdS5CFT4.Moduli.D3BornInfeld.sq n):=by
  fin_cases i<;>fin_cases a<;>norm_num [covJet,scalarJet,aForm,nJet,cross,basis,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,dot]<;>ring

def gaugeProfile(K:ℝ→ℝ)(r:ℝ):ℝ:=(1-K r)/r
def gaugeSlope(k kp r:ℝ):ℝ:= -kp/r-(1-k)/r^2
def actualA(K:ℝ→ℝ)(x:Vec)(i:Fin 3):Vec:=aForm (normal x) (gaugeProfile K (radius x)) i
def actualPhi(H:ℝ→ℝ)(x:Vec):Vec:=fun a=>H (radius x)*normal x a
theorem gaugeProfile_jet {K:ℝ→ℝ}{r kp:ℝ}(rp:0<r)(d:HasDerivAt K kp r):
    HasDerivAt (gaugeProfile K) (gaugeSlope (K r) kp r) r:=by
  apply ((d.const_sub 1).div (hasDerivAt_id r) rp.ne').congr_deriv
  unfold gaugeSlope
  simp only [id_eq];field_simp [rp.ne']

theorem cross_line_jet {v:ℝ→Vec}{dv:Vec}{t:ℝ}
    (d:∀a,HasDerivAt (fun r=>v r a) (dv a) t)(b:Vec)(a:Fin 3):
    HasDerivAt (fun r=>cross b (v r) a) (cross b dv a) t:=by
  fin_cases a
  · exact ((d 2).const_mul (b 1)).sub ((d 1).const_mul (b 2))
  · exact ((d 0).const_mul (b 2)).sub ((d 2).const_mul (b 0))
  · exact ((d 1).const_mul (b 0)).sub ((d 0).const_mul (b 1))

#print axioms raw_magnetic
#print axioms raw_covariant
#print axioms gaugeProfile_jet
end AdS5CFT4.Moduli.SU2Monopole
