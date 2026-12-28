import AdS5CFT4.Moduli.SU2MonopoleReducedDyon
/-! The single PS monopole's unbroken U(1) gauge-phase tangent.
The reduced D_i Phi field was previously computed from
hedgehog color jets. We check its covariant divergence from
the radial first-order equations and explicit angular jets,
without pretending that the pending full Cartesian profile
identification is a checked dependency. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped BigOperators

def normalDerivative(n:Vec)(r:ℝ)(i a:Fin 3):ℝ:=nJet n r i a

def tensorJet(n:Vec)(A C Ap Cp r:ℝ)(i j a:Fin 3):ℝ:=
    Ap*n i*n j*n a + (A-C)*(normalDerivative n r i j*n a+n j*normalDerivative n r i a)+
    Cp*n i*(δ j a-n j*n a)

def covDivergence(n:Vec)(f A C Ap Cp r:ℝ)(a:Fin 3):ℝ:=
    ∑i:Fin 3,(tensorJet n A C Ap Cp r i i a+
      cross (aForm n f i) (radialTensor n A C i) a)

theorem tensor_div_raw (n:Vec)(A C Ap Cp r:ℝ)(a:Fin 3):
    (∑i:Fin 3,tensorJet n A C Ap Cp r i i a)=
      n a*(Ap*D3BornInfeld.sq n+Cp*(1-D3BornInfeld.sq n)+(A-C)/r*(4-2*D3BornInfeld.sq n)):=by
  fin_cases a <;> norm_num [tensorJet,normalDerivative,nJet,δ,D3BornInfeld.sq,dot,Fin.sum_univ_succ] <;> ring

theorem connection_div_raw(n:Vec)(f A C:ℝ)(a:Fin 3):
    (∑i:Fin 3,cross (aForm n f i) (radialTensor n A C i) a)=2*f*C*n a:=by
  fin_cases a <;> norm_num [aForm,cross,radialTensor,basis,δ,Fin.sum_univ_succ] <;> ring

theorem actual_reduced_div {n:Vec}(nn:D3BornInfeld.sq n=1)(f A C Ap Cp r:ℝ)(a:Fin 3):
    covDivergence n f A C Ap Cp r a=n a*(Ap+2*(A-C)/r+2*f*C):=by
  unfold covDivergence
  rw [Finset.sum_add_distrib,tensor_div_raw,connection_div_raw,nn]
  ring

def radialA(v r:ℝ):ℝ:=(1-PSK v r^2)/r^2
def radialC(v r:ℝ):ℝ:=PSH v r*PSK v r/r
def radialAp(v r:ℝ):ℝ:=2*PSK v r^2*PSH v r/r^2-2*(1-PSK v r^2)/r^3
def radialCp(v r:ℝ):ℝ:=
    (radialA v r*PSK v r-PSH v r^2*PSK v r)/r-PSH v r*PSK v r/r^2

theorem radial_A_derivative {v r:ℝ}(vp:0<v)(rp:0<r):HasDerivAt (radialA v) (radialAp v r) r:=by
  apply ((((PSK_jet vp rp).pow 2).const_sub 1).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ rp.ne')).congr_deriv
  unfold radialAp
  simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
  field_simp [rp.ne'];ring

theorem radial_C_derivative {v r:ℝ}(vp:0<v)(rp:0<r):HasDerivAt (radialC v) (radialCp v r) r:=by
  apply (((PSH_jet vp rp).mul (PSK_jet vp rp)).div (hasDerivAt_id r) rp.ne').congr_deriv
  unfold radialCp radialA
  simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
  field_simp [rp.ne'];ring

theorem true_PS_reduced_Gauss {v r:ℝ}(rp:0<r)(n:Vec)(nn:D3BornInfeld.sq n=1)(a:Fin 3):
    covDivergence n (gaugeProfile (PSK v) r) (radialA v r) (radialC v r)
      (radialAp v r) (radialCp v r) r a=0:=by
  rw [actual_reduced_div nn]
  unfold radialA radialC radialAp gaugeProfile
  field_simp [rp.ne'];ring

#print axioms actual_reduced_div
#print axioms radial_A_derivative
#print axioms radial_C_derivative
#print axioms true_PS_reduced_Gauss
end AdS5CFT4.Moduli.SU2Monopole.Phase
