import AdS5CFT4.Gauge.STUHelicalExteriorPhysical
/-! Genuine four-component complex radial work, with no
diagonalization assumption. Slot zero is the dual metric field
and slots succ i are the three unequal-charge Maxwell modes.
Positive radial Jacobian and kinetic weights can be arbitrary;
the potential is the one already derived from the local action. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Finset Set Filter
open AdS5CFT4.Gauge.KIAll (absSq absSq_nonneg absSq_eq_zero)
open scoped Topology ComplexConjugate BigOperators
abbrev Four:=Fin 4→ℂ
def matter(v:Four):CVec:=fun i=>v i.succ
def potMatterC(D:Data)(k:ℝ)(a:CVec)(y:ℂ)(i:Fin 3):ℂ:=
  (gmass D k i:ℝ)*a i+(rank D*D.Q i:ℝ)*chargeDifference D k a y+
    (D.c*k:ℝ)*∑j:Fin 3,(eMix D i j:ℂ)*a j
def potMetricC(D:Data)(k:ℝ)(a:CVec)(y:ℂ):ℂ:= -(rank D*k:ℝ)*chargeDifference D k a y
def force(D:Data)(k:ℝ)(U:Four):Four:=
  Fin.cases (potMetricC D k (matter U) (U 0)) (potMatterC D k (matter U) (U 0))
def potential4(D:Data)(k:ℝ)(U:Four):ℝ:=potC D k (matter U) (U 0)
theorem actual_force(D:Data)(k:ℝ)(U:Four):
    ∑i:Fin 4,conj (U i)*force D k U i=(potential4 D k U:ℂ):=by
  apply Complex.ext <;>
    simp [force,potMetricC,potMatterC,matter,chargeDifference,overlapC,potential4,potC,csC,crossterm,
      eMix,Fin.sum_univ_succ,absSq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
    ring_nf <;>simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      pow_two] <;>ring
structure Coeff where
  D : ℝ→Data
  K : ℝ→Fin 4→ℝ
  W : ℝ→Fin 4→ℝ
  jac : ℝ→ℝ
  Kpos : ∀u∈ex,∀i,0<K u i
  Wpos : ∀u∈ex,∀i,0<W u i
  jacpos : ∀u∈ex,0<jac u
structure Canonical(C:Coeff)(k:ℝ)(s:ℂ) where
  U : ℝ→Four
  J : ℝ→Four
  uj : ∀u∈ex,∀i,HasDerivAt (fun t=>U t i) ((C.K u i:ℂ)⁻¹*J u i) u
  jj : ∀u∈ex,∀i,HasDerivAt (fun t=>J t i)
    ((C.W u i:ℂ)*s^2*U u i+(C.jac u:ℂ)*force (C.D u) k (U u) i) u
def workC{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)(u:ℝ):ℂ:=
  ∑i:Fin 4,conj (M.U u i)*M.J u i
def work{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)(u:ℝ):ℝ:=(conj s*workC M u).re
def energyLeg{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)(u:ℝ)(i:Fin 4):ℝ:=
  (C.K u i)⁻¹*absSq (M.J u i)+C.W u i*absSq s*absSq (M.U u i)
def energy{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)(u:ℝ):ℝ:=
  s.re*((∑i:Fin 4,energyLeg M u i)+C.jac u*potential4 (C.D u) k (M.U u))
theorem leg_jet{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s){u:ℝ}(hu:u∈ex)(i:Fin 4):
    HasDerivAt (fun t=>conj (M.U t i)*M.J t i)
      (((C.K u i)⁻¹:ℂ)*(absSq (M.J u i):ℂ)+(C.W u i:ℂ)*s^2*(absSq (M.U u i):ℂ)+
        (C.jac u:ℂ)*conj (M.U u i)*force (C.D u) k (M.U u) i) u:=by
  have E:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (M.uj u hu i)
  apply (E.fun_mul (M.jj u hu i)).congr_deriv
  change conj ((C.K u i:ℂ)⁻¹*M.J u i)*M.J u i+conj (M.U u i)*
    ((C.W u i:ℂ)*s^2*M.U u i+(C.jac u:ℂ)*force (C.D u) k (M.U u) i)=_
  rw [map_mul,map_inv₀,Complex.conj_ofReal]
  have A:=KIAll.General.conj_sq (M.J u i)
  have B:=KIAll.General.conj_sq (M.U u i)
  calc
    _=((C.K u i)⁻¹:ℂ)*(conj (M.J u i)*M.J u i)+(C.W u i:ℂ)*s^2*(conj (M.U u i)*M.U u i)+
        (C.jac u:ℂ)*conj (M.U u i)*force (C.D u) k (M.U u) i:=by push_cast;ring
    _=_:=by rw [A,B]
theorem total_jet{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s){u:ℝ}(hu:u∈ex):
    HasDerivAt (workC M)
      ((∑i:Fin 4,(((C.K u i)⁻¹:ℂ)*(absSq (M.J u i):ℂ)+(C.W u i:ℂ)*s^2*(absSq (M.U u i):ℂ)))+
        (C.jac u:ℂ)*(potential4 (C.D u) k (M.U u):ℂ)) u:=by
  have E:=(((leg_jet M hu 0).add (leg_jet M hu 1)).add (leg_jet M hu 2)).add (leg_jet M hu 3)
  have F:=actual_force (C.D u) k (M.U u)
  rw [←F]
  unfold workC
  norm_num [Fin.sum_univ_succ,add_assoc,Pi.add_def] at E ⊢
  apply E.congr_deriv
  ring
theorem actual_energy_jet{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s){u:ℝ}(hu:u∈ex):
    HasDerivAt (work M) (energy M u) u:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt u ((total_jet M hu).const_mul (conj s))).congr_deriv
  unfold energy energyLeg absSq
  simp [Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,pow_two]
  ring
theorem positive_energy{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)(hk:k≠0)(hs:0<s.re)
    (high:∀u∈ex,strictHigh (C.D u) k){u:ℝ}(hu:u∈ex):
    0≤energy M u∧(energy M u=0→∀i,M.U u i=0∧M.J u i=0):=by
  have S:0<absSq s:=by unfold absSq;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg _)
  have L(i:Fin 4):0≤energyLeg M u i:=by
    unfold energyLeg
    exact add_nonneg (mul_nonneg (inv_pos.mpr (C.Kpos u hu i)).le (absSq_nonneg _))
      (mul_nonneg (mul_nonneg (C.Wpos u hu i).le S.le) (absSq_nonneg _))
  have Z:0≤C.jac u*potential4 (C.D u) k (M.U u):=
    mul_nonneg (C.jacpos u hu).le (positive_high (C.D u) hk (high u hu) (matter (M.U u)) (M.U u 0)).1
  have A:0≤∑i:Fin 4,energyLeg M u i:=Finset.sum_nonneg (fun i _=>L i)
  refine ⟨mul_nonneg hs.le (add_nonneg A Z),?_⟩
  intro E i
  unfold energy at E
  have H:(∑i:Fin 4,energyLeg M u i)+C.jac u*potential4 (C.D u) k (M.U u)=0:=
    (mul_eq_zero.mp E).resolve_left hs.ne'
  have B:∑i:Fin 4,energyLeg M u i=0:=by linarith
  have I:energyLeg M u i≤∑j:Fin 4,energyLeg M u j:=
    Finset.single_le_sum (fun j _=>L j) (mem_univ i)
  have E0:energyLeg M u i=0:=le_antisymm (by rwa [B] at I) (L i)
  unfold energyLeg at E0
  have X:0<(C.K u i)⁻¹:=inv_pos.mpr (C.Kpos u hu i)
  have Y:0<C.W u i*absSq s:=mul_pos (C.Wpos u hu i) S
  have T:C.W u i*absSq s*absSq (M.U u i)=0:=by
    linarith [mul_nonneg X.le (absSq_nonneg (M.J u i)),mul_nonneg Y.le (absSq_nonneg (M.U u i))]
  have R:(C.K u i)⁻¹*absSq (M.J u i)=0:=by linarith
  exact ⟨absSq_eq_zero ((mul_eq_zero.mp T).resolve_left Y.ne'),
    absSq_eq_zero ((mul_eq_zero.mp R).resolve_left X.ne')⟩
#print axioms actual_force
#print axioms actual_energy_jet
#print axioms positive_energy
end AdS5CFT4.Gauge.STUHelicalExterior
