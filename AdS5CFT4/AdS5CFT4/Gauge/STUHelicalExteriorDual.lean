import AdS5CFT4.Gauge.STUHelicalExteriorCS
/-! Original two-dimensional massive KK vector (h_x=0 gauge
for k≠0) and three transverse Maxwell amplitudes.
The background electric charge Q_i is constant along the radial
direction; original Maxwell cross term becomes Q_i a_i K by
the true product rule. The metric vector momentum P=R⁵K/c+ΣQ_i a_i
is dualized as y=P/k, with a genuine positive kinetic coefficient.
No replacement of the metric by an assumed mass matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Finset
open scoped BigOperators
def overlap(D:Data)(a:V):ℝ:=∑i:Fin 3,D.Q i*a i
def KKp(D:Data)(k:ℝ):ℝ:=D.R^3*k^2*D.f/D.c
def KKw(D:Data)(k:ℝ):ℝ:=D.R^3*k^2*D.c/D.f
def KKcurv(D:Data):ℝ:=D.R^5/D.c
def L(D:Data)(k:ℝ)(a dtA drA:V)(ht hr dhtR dhrT:ℝ):ℝ:=
  (∑i:Fin 3,(w D i*(dtA i)^2-p D i*(drA i)^2-gmass D k i*(a i)^2)/2)+
  KKcurv D*(dhtR-dhrT)^2/2+(KKw D k*ht^2-KKp D k*hr^2)/2+
  overlap D a*(dhtR-dhrT)-csWork D k a
def momentum(D:Data)(a:V)(dhtR dhrT:ℝ):ℝ:=
  KKcurv D*(dhtR-dhrT)+overlap D a
theorem metric_local_variation(D:Data)(k:ℝ)(a dtA drA:V)
    (ht hr dhtR dhrT v0 v1 dv0 dv1:ℝ):
    HasDerivAt (fun ε:ℝ=>L D k a dtA drA (ht+ε*v0) (hr+ε*v1)
      (dhtR+ε*dv1) (dhrT+ε*dv0))
      (KKw D k*ht*v0-KKp D k*hr*v1+momentum D a dhtR dhrT*(dv1-dv0)) 0:=by
  have J(c d:ℝ):HasDerivAt (fun ε:ℝ=>c+ε*d) d 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c
  have K:HasDerivAt (fun ε:ℝ=>dhtR+ε*dv1-(dhrT+ε*dv0)) (dv1-dv0) 0:=
    (J dhtR dv1).sub (J dhrT dv0)
  unfold L
  apply (((((K.pow 2).const_mul (KKcurv D)).div_const 2).const_add _).add
      ((((J ht v0).pow 2).const_mul (KKw D k)).sub (((J hr v1).pow 2).const_mul (KKp D k)) |>.div_const 2)).add
      (K.const_mul (overlap D a)) |>.sub_const _ |>.congr_deriv
  unfold momentum
  simp only [zero_mul,add_zero]
  ring
def crossVariation(D:Data)(i:Fin 3)(a dtA drA ht hr dhtR dhrT:ℝ):ℝ:=
  -D.Q i*(dtA*hr-drA*ht)
theorem cross_boundary(D:Data)(i:Fin 3){t r:ℝ}{a ht hr:ℝ→ℝ→ℝ}
    {dtA drA dhtR dhrT:ℝ}
    (A:HasDerivAt (fun s=>a s r) dtA t)(B:HasDerivAt (a t) drA r)
    (C:HasDerivAt (fun s=>hr s r) dhtR t)(F:HasDerivAt (ht t) dhrT r):
    crossVariation D i (a t r) dtA drA (ht t r) (hr t r) dhtR dhrT=
      D.Q i*a t r*(dhtR-dhrT)-D.Q i*(deriv (fun s=>a s r*hr s r) t-
        deriv (fun s=>a t s*ht t s) r):=by
  unfold crossVariation
  rw [(A.fun_mul C).deriv,(B.fun_mul F).deriv]
  ring
def py(D:Data):ℝ:=D.f/(D.c*D.R^3)
def wy(D:Data):ℝ:=D.c/(D.f*D.R^3)
def curlFrom(D:Data)(k:ℝ)(a:V)(y:ℝ):ℝ:=D.c/D.R^5*(k*y-overlap D a)
theorem actual_dual_curl(D:Data){k:ℝ}(hk:k≠0)(a:V)(dhtR dhrT:ℝ):
    curlFrom D k a (momentum D a dhtR dhrT/k)=dhtR-dhrT:=by
  unfold curlFrom momentum KKcurv
  field_simp [hk,D.Rpos.ne',D.cpos.ne'];ring
theorem metric_reconstruction(D:Data){k:ℝ}(hk:k≠0){ht hr Pt Pr:ℝ}
    (E:KKw D k*ht+Pr=0)(F:KKp D k*hr+Pt=0):
    ht= -py D*(Pr/k)/k ∧ hr= -wy D*(Pt/k)/k:=by
  have N:KKw D k≠0:=(div_pos (mul_pos (mul_pos (pow_pos D.Rpos _) (sq_pos_of_ne_zero hk)) D.cpos) D.fpos).ne'
  have M:KKp D k≠0:=(div_pos (mul_pos (mul_pos (pow_pos D.Rpos _) (sq_pos_of_ne_zero hk)) D.fpos) D.cpos).ne'
  refine ⟨?_,?_⟩
  · have H:ht= -Pr/KKw D k:=by apply (eq_div_iff N).mpr;linarith only [E]
    rw [H]
    unfold KKw py
    field_simp [hk,D.Rpos.ne',D.cpos.ne',D.fpos.ne'] <;>ring
  · have H:hr= -Pt/KKp D k:=by apply (eq_div_iff M).mpr;linarith only [F]
    rw [H]
    unfold KKp wy
    field_simp [hk,D.Rpos.ne',D.cpos.ne',D.fpos.ne'] <;>ring
def rank(D:Data):ℝ:=D.c/D.R^5
def potMatter(D:Data)(k:ℝ)(a:V)(y:ℝ)(i:Fin 3):ℝ:=
  gmass D k i*a i+rank D*D.Q i*(overlap D a-k*y)+csSource D k a i
def potMetric(D:Data)(k:ℝ)(a:V)(y:ℝ):ℝ:=rank D*k*(k*y-overlap D a)
def potential(D:Data)(k:ℝ)(a:V)(y:ℝ):ℝ:=
  (∑i:Fin 3,gmass D k i*(a i)^2)/2+rank D*(overlap D a-k*y)^2/2+csWork D k a
theorem potential_variation(D:Data)(k:ℝ)(a v:V)(y z:ℝ):
    HasDerivAt (fun ε:ℝ=>potential D k (fun i=>a i+ε*v i) (y+ε*z))
      ((∑i:Fin 3,potMatter D k a y i*v i)+potMetric D k a y*z) 0:=by
  have J(c d:ℝ):HasDerivAt (fun ε:ℝ=>c+ε*d) d 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c
  have O:HasDerivAt (fun ε:ℝ=>overlap D (fun i=>a i+ε*v i)) (overlap D v) 0:=by
    unfold overlap
    have E:=((((J (a 0) (v 0)).const_mul (D.Q 0)).add
      ((J (a 1) (v 1)).const_mul (D.Q 1))).add ((J (a 2) (v 2)).const_mul (D.Q 2)))
    simpa only [Fin.sum_univ_three,Pi.add_def] using E
  have K:=O.sub ((J y z).const_mul k)
  unfold potential
  simp only [Fin.sum_univ_three]
  have S0:=(((J (a 0) (v 0)).pow 2).const_mul (gmass D k 0))
  have S1:=(((J (a 1) (v 1)).pow 2).const_mul (gmass D k 1))
  have S2:=(((J (a 2) (v 2)).pow 2).const_mul (gmass D k 2))
  have M:=(((S0.add S1).add S2).div_const 2).add (((K.pow 2).const_mul (rank D)).div_const 2)
  apply (M.add (cs_jet D k a v)).congr_deriv
  simp only [potMatter,potMetric,zero_mul,add_zero,Fin.sum_univ_three,Pi.sub_apply,Pi.pow_apply]
  unfold overlap
  simp only [Fin.sum_univ_three]
  ring
theorem matter_curl_identity(D:Data)(k:ℝ)(a:V)(y:ℝ)(i:Fin 3):
    gmass D k i*a i-D.Q i*curlFrom D k a y+csSource D k a i=potMatter D k a y i:=by
  unfold potMatter curlFrom rank;ring
theorem metric_curl_identity(D:Data)(k:ℝ)(a:V)(y:ℝ):
    k*curlFrom D k a y=potMetric D k a y:=by unfold curlFrom potMetric rank;ring
#print axioms metric_local_variation
#print axioms cross_boundary
#print axioms potential_variation
#print axioms metric_reconstruction
end AdS5CFT4.Gauge.STUHelicalExterior
