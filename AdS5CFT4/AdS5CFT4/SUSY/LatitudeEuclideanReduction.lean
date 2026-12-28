import AdS5CFT4.SUSY.LatitudeEuclideanProfile
/-! Actual Euclidean fundamental string on either of the two
regular caps: conjugation of the physical induced two-gamma
projector by the selected classical source KSE solution (A.3)
has exactly the same boundary-angle matrix on the H-projected
seeds. Necessity of H from unrestricted angular evolution is
not assumed; we exhibit the full family in this invariant
sector and establish its dimension in a separate leaf. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

lemma PQ_square:(P*Q)*(P*Q)= -1:=by
 rw [show (P*Q)*(P*Q)=P*(Q*P)*Q by noncomm_ring,lg_anti 1 0 (by decide),mul_neg,neg_mul,
     show P*(P*Q)*Q=(P*P)*(Q*Q) by noncomm_ring,lg_sq 0,lg_sq 1,mul_one]
lemma PQ_H:(P*Q)*H= -(A*B):=by
 unfold H
 rw [show (P*Q)*(P*Q*A*B)=((P*Q)*(P*Q))*(A*B) by noncomm_ring,PQ_square,neg_mul,one_mul]
lemma PB_H:(P*B)*H=A*Q:=by
 unfold H
 calc
  _=P*(B*P)*Q*A*B:=by noncomm_ring
  _= -(B*Q*A*B):=by rw [lg_anti 3 0 (by decide),mul_neg,neg_mul,neg_mul,neg_mul,
    show P*(P*B)*Q*A*B=(P*P)*(B*Q*A*B) by noncomm_ring,lg_sq 0,one_mul]
  _=Q*(B*A)*B:=by rw [show B*Q*A*B=(B*Q)*A*B by noncomm_ring,lg_anti 3 1 (by decide)];noncomm_ring
  _= -(Q*A):=by rw [lg_anti 3 2 (by decide),mul_neg,neg_mul,←mul_assoc Q A B,mul_assoc (Q*A) B B,lg_sq 3,mul_one]
  _=_:=by rw [lg_anti 1 2 (by decide),neg_neg]
lemma AB_on_H(v:V32)(h:H *ᵥ v=v):(A*B) *ᵥ v= -((P*Q) *ᵥ v):=by
 have E:=congrArg (fun w:V32=>(P*Q) *ᵥ w) h
 rw [Matrix.mulVec_mulVec,PQ_H,Matrix.neg_mulVec] at E
 exact neg_eq_iff_eq_neg.mp E
lemma AQ_on_H(v:V32)(h:H *ᵥ v=v):(A*Q) *ᵥ v=(P*B) *ᵥ v:=by
 have E:=congrArg (fun w:V32=>(P*B) *ᵥ w) h
 rwa [Matrix.mulVec_mulVec,PB_H] at E

def boundaryJ(c s:ℝ):M32:=(c:ℂ) • (P*Q)+(s:ℂ) • (P*B)
lemma projected_readout(x y r t d:ℝ)(hrel:r*Real.sin y=t*Real.sinh x)(v:V32)(hh:H *ᵥ v=v):
 (ETransport x y*(eRad d*eAng r t)*ETransport x y) *ᵥ v=
 (((r*Real.cos y-d*t*Real.cosh x:ℝ):ℂ)) • ((P*Q) *ᵥ v)+
 (((d*r*Real.cos y+t*Real.cosh x:ℝ):ℂ)) • ((P*B) *ᵥ v):=by
 rw [projected_transport x y r t d hrel v hh,JA,JB,Matrix.add_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,AQ_on_H v hh,AB_on_H v hh]
 push_cast
 module

theorem cap_sandwich(c s e r R x y:ℝ)(h0:c^2+s^2=1)(he:e^2=1)(hr:0<r)(hn:R+e*c≠0)
 (hx:Real.cosh x=R)(hy:Real.cos y=capCos c e R)
 (hrel:r*Real.sin y=capSin c s e r R*Real.sinh x)(v:V32)(hh:H *ᵥ v=v):
 let t:=capSin c s e r R
 let d:=capSlope c s e R
 (ETransport x y*eVol r t d*ETransport x y) *ᵥ v=boundaryJ c s *ᵥ v:=by
 dsimp only
 let t:=capSin c s e r R
 let d:=capSlope c s e R
 have E:=cap_coefficients c s e r R h0 he hr hn
 have E1:r*capCos c e R-d*t*R=c*eNorm r t d:=E.1
 have E2:d*r*capCos c e R+t*R=s*eNorm r t d:=E.2
 rw [eVol,mul_smul_comm,smul_mul_assoc,Matrix.smul_mulVec,
   projected_readout x y r t d hrel v hh,hx,hy,E1,E2,smul_add,smul_smul,smul_smul]
 have hN:((eNorm r t d:ℝ):ℂ)≠0:=by exact_mod_cast (eNorm_pos (s:=t) (d:=d) hr).ne'
 have F(a:ℝ):((eNorm r t d:ℝ):ℂ)⁻¹*((a*eNorm r t d:ℝ):ℂ)=(a:ℂ):=by
  rw [Complex.ofReal_mul,mul_comm (a:ℂ),←mul_assoc,inv_mul_cancel₀ hN,one_mul]
 rw [F,F,boundaryJ,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]

def ar(τ:ℝ):M32:=rot (Real.cos (τ/2):ℂ) (Real.sin (τ/2):ℂ) (P*Q)
def sr(τ:ℝ):M32:=rot (Real.cos (τ/2):ℂ) (Real.sin (τ/2):ℂ) (A*B)
theorem angular_vanish(τ:ℝ)(v:V32)(h:H *ᵥ v=v):ar τ *ᵥ (sr τ *ᵥ v)=v:=by
 have E:sr τ *ᵥ v=rot (Real.cos (τ/2):ℂ) (-(Real.sin (τ/2):ℂ)) (P*Q) *ᵥ v:=by
  unfold sr rot
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,AB_on_H _ h,smul_neg,neg_smul,Matrix.neg_mulVec]
 rw [E,Matrix.mulVec_mulVec,ar,rot_inverse _ _ (-1) _ (by rw [PQ_square,neg_one_smul])
   (by simpa using T_identity τ),Matrix.one_mulVec]

def ew(ρ θ:ℝ)(p:V32×V32):V32×V32:=
 (ETransport ρ θ *ᵥ p.1,ETransport (-ρ) (-θ) *ᵥ p.2)
lemma ew_inverse(ρ θ:ℝ)(p:V32×V32):ew (-ρ) (-θ) (ew ρ θ p)=p:=by
 apply Prod.ext
 · simp only [ew,Matrix.mulVec_mulVec]
   have E:=E_inverse (-ρ) (-θ)
   rw [neg_neg,neg_neg] at E
   rw [E,Matrix.one_mulVec]
 · simp only [ew,neg_neg,Matrix.mulVec_mulVec,E_inverse,Matrix.one_mulVec]
lemma ew_inj(ρ θ:ℝ):Function.Injective (ew ρ θ):=by
 intro p q E
 have J:=congrArg (ew (-ρ) (-θ)) E
 simpa only [ew_inverse] using J

def boundaryκ(c s:ℝ)(p:V32×V32):V32×V32:=
 (Complex.I • (boundaryJ c s *ᵥ p.2),Complex.I • (boundaryJ c s *ᵥ p.1))

/-- For both cap signs e=±1, every chosen angular-invariant
Killing seed obeys the original physical κ precisely when the
same boundary-angle projection holds. The solution θ is supplied
by its actual sine/cosine cap profile at this radius. -/
theorem actual_cap_projection(c s e ρ θ:ℝ)(h0:c^2+s^2=1)(hc:|c|≤1)(he:e^2=1)(hρ:0<ρ)
 (hcos:Real.cos θ=capCos c e (Real.cosh ρ))
 (hsin:Real.sin θ=capSin c s e (Real.sinh ρ) (Real.cosh ρ))
 (p:V32×V32)(h1:H *ᵥ p.1=p.1)(h2:H *ᵥ p.2=p.2):
 let r:=Real.sinh ρ
 let t:=Real.sin θ
 let d:=capSlope c s e (Real.cosh ρ)
 eK r t d (ew ρ θ p)=ew ρ θ p ↔ boundaryκ c s p=p:=by
 dsimp only
 obtain ⟨hn,hr,_⟩:=regular_profile c s e ρ h0 hc he hρ
 have positive(v:V32)(hv:H *ᵥ v=v):
  (ETransport ρ θ*eVol (Real.sinh ρ) (Real.sin θ) (capSlope c s e (Real.cosh ρ))*ETransport ρ θ) *ᵥ v=
  boundaryJ c s *ᵥ v:=by
   rw [hsin]
   exact cap_sandwich c s e _ _ ρ θ h0 he hr hn.ne' rfl hcos (by rw [hsin,mul_comm]) v hv
 have negative(v:V32)(hv:H *ᵥ v=v):
  (ETransport (-ρ) (-θ)*eVol (Real.sinh ρ) (Real.sin θ) (capSlope c s e (Real.cosh ρ))*ETransport (-ρ) (-θ)) *ᵥ v=
  boundaryJ c s *ᵥ v:=by
   rw [hsin]
   apply cap_sandwich c s e _ _ (-ρ) (-θ) h0 he hr hn.ne' (Real.cosh_neg ρ)
       (by rw [Real.cos_neg,hcos]) _ v hv
   rw [Real.sin_neg,Real.sinh_neg,hsin,mul_neg,mul_neg,mul_comm]
 have E:ew (-ρ) (-θ) (eK (Real.sinh ρ) (Real.sin θ) (capSlope c s e (Real.cosh ρ)) (ew ρ θ p))=boundaryκ c s p:=by
  apply Prod.ext
  · simp only [ew,eK,boundaryκ,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    rw [←mul_assoc,negative _ h2]
  · simp only [ew,eK,boundaryκ,neg_neg,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    rw [←mul_assoc,positive _ h1]
 constructor
 · intro J
   rw [←E,J,ew_inverse]
 · intro J
   apply ew_inj (-ρ) (-θ)
   rw [E,J,ew_inverse]
#print axioms cap_sandwich
#print axioms angular_vanish
#print axioms actual_cap_projection
end AdS5CFT4.SUSY.IIBSpin.Latitude
