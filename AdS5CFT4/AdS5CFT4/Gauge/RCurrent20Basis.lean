import AdS5CFT4.Gauge.RCurrent20Source
/-! Two actual orthonormal neutral 20' polarizations inside the
three Cartan planes. In the sign convention for the canonical
holographic scalar source used in 1207.3912, take O_a=−w_a·B,
where B_i is the real two-scalar plane norm. This sign convention
is a choice of operator orientation, not a nonrenormalization
theorem. The actual free color covariance and leading OPE determine
each selected coefficient independently of the thermal bulk sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real Finset
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.RCurrent
open AdS5CFT4.Protected.Witten.MaxwellSource
open scoped BigOperators

def weight : Fin 2→Flav→ℝ:= ![![1/√6,1/√6,-2/√6],![1/√2,-1/√2,0]]

theorem weight_trace (a:Fin 2):∑i:Flav,weight a i=0:=by
  fin_cases a <;>norm_num [weight,Fin.sum_univ_three] <;>ring

theorem weight_orthogonal (a b:Fin 2):
    (∑i:Flav,weight a i*weight b i)=if a=b then 1 else 0:=by
  have H:√(2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  have K:√(6:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  fin_cases a <;>fin_cases b <;>norm_num [weight,Fin.sum_univ_three] <;>
    field_simp [H,K] <;>nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (by norm_num:0≤(6:ℝ))]

theorem actual_projector (i j:Flav):
    (∑a:Fin 2,weight a i*weight a j)=proj i j:=by
  have H:√(2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  have K:√(6:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i <;>fin_cases j <;>norm_num [weight,Fin.sum_univ_two,proj] <;>
    field_simp [H,K] <;>nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (by norm_num:0≤(6:ℝ)),
      show (√(2:ℝ))^2*(√(6:ℝ))^2=12 by rw [sq_sqrt (by norm_num),sq_sqrt (by norm_num)];norm_num]

def operator20 {d:ℕ}(φ:Field d)(a:Fin 2):ℝ:=
  -∑j:Flav,weight a j*bilinear φ φ j

theorem reconstruct20 {d:ℕ}(φ:Field d)(i:Flav):
    primary20 φ i= -∑a:Fin 2,weight a i*operator20 φ a:=by
  unfold operator20
  calc
    _=∑j:Flav,proj i j*bilinear φ φ j:=by
      fin_cases i <;>norm_num [proj,primary20,mean,Fin.sum_univ_three] <;>ring
    _=∑j:Flav,(∑a:Fin 2,weight a i*weight a j)*bilinear φ φ j:=by simp_rw [actual_projector]
    _=_:=by norm_num [Fin.sum_univ_two,Fin.sum_univ_three];ring

def coefficient (i:Flav)(a:Fin 2):ℝ:= -weight a i/(4*π^2)

theorem measured_ope_coeff {d:ℕ}(φ:Field d)(i:Flav){x:E4}(hx:x≠0)(μ ν:Idx):
    singleWick i i φ φ x μ ν=
      (2*eta μ ν/‖x‖^4-8*x μ*x ν/‖x‖^6)*
        ((∑a:Fin 2,coefficient i a*operator20 φ a)+Cφ*mean φ):=by
  rw [actual_projection φ i hx μ ν,reconstruct20]
  unfold coefficient Cφ
  norm_num [Fin.sum_univ_two]
  ring

#print axioms weight_orthogonal
#print axioms actual_projector
#print axioms measured_ope_coeff
end AdS5CFT4.Gauge.RCurrent20OPE
