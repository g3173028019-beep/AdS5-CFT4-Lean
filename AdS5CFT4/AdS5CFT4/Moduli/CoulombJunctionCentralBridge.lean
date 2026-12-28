import AdS5CFT4.Moduli.CoulombJunctionCentralMass
/-! Physical constant-τ Einstein-frame three-string central-charge
dictionary. The already established actual Nambu--Goto variational
minimum now equals the independently computed generic two-vector
central-charge expression, with endpoint normalization shown. -/
noncomputable section
namespace AdS5CFT4.Moduli.JunctionCentral
open Junction SUSY.IIBSpin TwoCharge StaticForce UpperHalfPlane
open scoped BigOperators

def fRay(p q:Fin 3→ℤ)(τ:ℍ)(i:Fin 3):ℂ:=junctionForce (p i) (q i) τ

theorem moment_cartan(T:ℝ)(w:Fin 3→ℝ)(a:Fin 3→D3Transverse):
    moment T w a=centralVector (fun i I=>T*a i I) w:=by
  funext I
  simp [moment,centralVector,WithLp.ofLp_sum,PiLp.smul_apply,
    Finset.sum_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem fRay_cross(p q:Fin 3→ℤ)(τ:ℍ)
    (h:∀i,p i≠0∨q i≠0)(i j:Fin 3):
    cross (fRay p q τ) i j=(q i:ℝ)*(p j:ℝ)-(p i:ℝ)*(q j:ℝ):=by
  have tp:0<Real.sqrt τ.im:=Real.sqrt_pos.mpr τ.im_pos
  unfold cross fRay
  rw [actual_force _ _ _ (h i),actual_force _ _ _ (h j)]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,chargePeriod,
    Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,
    Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,zero_add]
  field_simp [tp.ne']
  rw [Real.sq_sqrt τ.im_pos.le,show (↑τ:ℂ).im=τ.im from rfl];ring

theorem actual_junction_central {k:ℕ}(hk:0<k){α hInf:ℝ}(ap:0<α)(h0:0≤hInf)
    (P:Fin k→D3Transverse)(Q:Fin k→ℝ)(hQ:∀i,0<Q i)
    (j:Plane)(p q:Fin 3→ℤ)(τ:ℍ)(hpq:∀i,p i≠0∨q i≠0)
    (hp:∑i,p i=0)(hq:∑i,q i=0)(J:D3Transverse)(ell:Fin 3→ℝ)(he:∀i,0<ell i):
    let f:=fRay p q τ
    let T:=stringTension α
    let E:=electric T j f ell J
    let M:=magnetic T j f ell J
    IsLeast (junctionEnergies α hInf P Q p q τ (rayEnds (fun i=>force j (p i) (q i) τ) J ell))
      (Real.sqrt (massSum E M+2*Real.sqrt (D E M))):=by
  have hf:∑i,fRay p q τ i=0:=(forces_balance_iff p q τ hpq).mpr ⟨hp,hq⟩
  have Tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  have C:=ray_largest_central Tp.le j (fRay p q τ) ell J hf (fun i=>(he i).le)
  dsimp only
  rw [C]
  exact actual_junction_minimum hk ap h0 P Q hQ j p q τ hpq hp hq J ell he

theorem actual_junction_independent {α:ℝ}(ap:0<α)(j:Plane)(p q:Fin 3→ℤ)(τ:ℍ)
    (hpq:∀i,p i≠0∨q i≠0)(hp:∑i,p i=0)(hq:∑i,q i=0)
    (J:D3Transverse)(ell:Fin 3→ℝ)(he:∀i,0<ell i)
    (nonparallel:p 0*q 1-q 0*p 1≠0):
    0<D (electric (stringTension α) j (fRay p q τ) ell J)
      (magnetic (stringTension α) j (fRay p q τ) ell J):=by
  have hf:∑i,fRay p q τ i=0:=(forces_balance_iff p q τ hpq).mpr ⟨hp,hq⟩
  apply ray_nonparallel_charge (inv_pos.mpr (stringScale_pos ap)) j _ ell J hf he
  rw [fRay_cross p q τ hpq]
  intro H
  apply nonparallel
  have E:(p 0:ℝ)*(q 1:ℝ)-(q 0:ℝ)*(p 1:ℝ)=0:=by linarith
  exact_mod_cast E

#print axioms moment_cartan
#print axioms fRay_cross
#print axioms actual_junction_central
#print axioms actual_junction_independent
end AdS5CFT4.Moduli.JunctionCentral
