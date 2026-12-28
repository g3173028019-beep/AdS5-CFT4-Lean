import AdS5CFT4.Gauge.CAPlanarGeometry
/-! Actual radial null-generator covectors, inverse metric contractions,
affineness and transverse expansion of planar null boundary. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Matrix Finset Filter
open AdS5CFT4.Moduli.Black
open scoped BigOperators Topology

def staticJet (L r f df:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![-df,-df/f^2,2*r/L^2,2*r/L^2,2*r/L^2]
def SD (L H r:ℝ)(a i j:Fin 5):ℝ:=if a=1 then staticJet L r (F L H r) (FD L H r) i j else 0
def statConn (L H r:ℝ)(i a b:Fin 5):ℝ:=
  ∑j:Fin 5,staticInverse L r (F L H r) i j*(SD L H r a j b+SD L H r b j a-SD L H r j a b)/2

theorem actual_static_jet {L H r:ℝ}(rp:0<r)(fn:F L H r≠0)(i j:Fin 5):
    HasDerivAt (fun s=>staticMetric L s (F L H s) i j) (staticJet L r (F L H r) (FD L H r) i j) r:=by
  by_cases ij:i=j
  · subst j
    fin_cases i
    · simpa [staticMetric,diag,staticJet] using (lapse_derivative L H rp).const_mul (-1)
    · change HasDerivAt (fun s=>1/lapse L H s) (-lapseD L H r/(lapse L H r)^2) r
      have A:=((hasDerivAt_const r (1:ℝ)).div (lapse_derivative L H rp) fn)
      apply A.congr_deriv
      simp
    · simpa [staticMetric,diag,staticJet] using ((hasDerivAt_id' r).fun_pow 2).div_const (L^2)
    · simpa [staticMetric,diag,staticJet] using ((hasDerivAt_id' r).fun_pow 2).div_const (L^2)
    · simpa [staticMetric,diag,staticJet] using ((hasDerivAt_id' r).fun_pow 2).div_const (L^2)
  · simpa [staticMetric,staticJet,Matrix.diagonal_apply,ij] using hasDerivAt_const r (0:ℝ)

def nullCov (α f sign:ℝ):V5:=![sign*α,α/f,0,0,0]
def raised (L r f α sign:ℝ):V5:=fun i=>∑j:Fin 5,staticInverse L r f i j*nullCov α f sign j
def nullPair (L r f α s t:ℝ):ℝ:=∑i:Fin 5,raised L r f α s i*nullCov α f t i

theorem raised_entries {L r f α s:ℝ}(fn:f≠0):
    raised L r f α s= ![-s*α/f,α,0,0,0]:=by
  funext i
  fin_cases i <;>norm_num [raised,staticInverse,oppositeDiag,nullCov,Fin.sum_univ_succ,Matrix.diagonal_apply]
  all_goals field_simp [fn] <;>ring

theorem actual_null_pair {L r f α:ℝ}(fn:f≠0):
    nullPair L r f α 1 1=0 ∧ nullPair L r f α (-1) (-1)=0 ∧
      nullPair L r f α (-1) 1=2*α^2/f:=by
  simp only [nullPair,raised_entries fn]
  norm_num [nullCov,Fin.sum_univ_succ]
  constructor <;> ring <;>simp

theorem radial_connection (L H r:ℝ):
    statConn L H r 0 0 0=0 ∧ statConn L H r 0 1 1=0 ∧
    statConn L H r 0 0 1=FD L H r/(2*F L H r) ∧
    statConn L H r 0 1 0=FD L H r/(2*F L H r) ∧
    statConn L H r 1 0 1=0 ∧ statConn L H r 1 1 0=0 ∧
    statConn L H r 1 0 0=F L H r*FD L H r/2 ∧
    (F L H r≠0→statConn L H r 1 1 1= -FD L H r/(2*F L H r)):=by
  norm_num [statConn,staticInverse,oppositeDiag,SD,staticJet,Fin.sum_univ_succ,Matrix.diagonal_apply]
  constructor
  · ring
  · intro h; field_simp [h]

theorem affine_radial {L H r:ℝ}(fn:F L H r≠0)(α s:ℝ)(signSq:s^2=1):
    let f:=F L H r
    let fp:=FD L H r
    let kt:= -s*α/f
    let kr:=α
    kr*(s*α*fp/f^2)+2*statConn L H r 0 0 1*kt*kr=0 ∧
    statConn L H r 1 0 0*kt^2+statConn L H r 1 1 1*kr^2=0:=by
  obtain ⟨_,_,C,_,_,_,A,B⟩:=radial_connection L H r
  dsimp
  rw [C,A,B fn]
  constructor <;>field_simp [fn]
  · ring
  · linear_combination α^2*FD L H r*signSq

def sectionArea(L r:ℝ):ℝ:=sqrt (Matrix.diagonal (fun _:Fin 3=>r^2/L^2)).det

theorem area_readout {L r:ℝ}(Lp:0<L)(rp:0<r):sectionArea L r=r^3/L^3:=by
  rw [sectionArea,det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [←sqrt_sq (show 0≤r^3/L^3 by positivity)]
  congr 1
  ring

theorem actual_expansion {L r:ℝ}(Lp:0<L)(rp:0<r)(α:ℝ):
    HasDerivAt (fun l:ℝ=>log (sectionArea L (r+α*l))) (3*α/r) 0:=by
  have E:(fun l:ℝ=>sectionArea L (r+α*l))=ᶠ[𝓝 (0:ℝ)] (fun l=> (r+α*l)^3/L^3):=by
    have C:ContinuousAt (fun l:ℝ=>r+α*l) 0:=by fun_prop
    filter_upwards [C.eventually (lt_mem_nhds (by simpa using rp))] with l hl
    exact area_readout Lp hl
  have A:=(((hasDerivAt_id' (0:ℝ)).const_mul α).const_add r).fun_pow 3 |>.div_const (L^3)
  have B:=A.log (by simpa using div_ne_zero (pow_ne_zero 3 rp.ne') (pow_ne_zero 3 Lp.ne'))
  have Elog:(fun l:ℝ=>log (sectionArea L (r+α*l)))=ᶠ[𝓝 0](fun l=>log ((r+α*l)^3/L^3)):=by
    filter_upwards [E] with x hx
    exact congrArg log hx
  apply (B.congr_of_eventuallyEq Elog).congr_deriv
  simp
  field_simp [Lp.ne',rp.ne']

#print axioms actual_static_jet
#print axioms actual_null_pair
#print axioms affine_radial
#print axioms actual_expansion
end AdS5CFT4.Gauge.CAPlanar
