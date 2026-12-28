import AdS5CFT4.Moduli.KKWeylSpectrum
/-! Field-by-field Weyl/cylinder one-loop weights. We use the standard
AdS "+" boundary condition, whose contribution is −1/2 the auxiliary
four-dimensional conformal-field coefficient. Source arXiv:1410.3273,
(3.3), (3.4), (4.9), (5.1–5.3), (6.3) and Appendix D.
The spectral formula for a and cylinder energy, and the stated
proposal for c, are imported physical formulae at this step.
The latter was constrained by heat-kernel and consistency conditions,
not a full independent derivation for all mixed-spin kinetic operators.
No p-level cancellation is assumed. All arithmetic is exact rational. -/
namespace AdS5CFT4.Moduli.KKWeyl

/-- Physical statistics times SO(4) little-group dimension. -/
def spinTrace (d e:ℕ):ℚ:=(-1:ℚ)^(d+e)*d*e

/-- x=Δ−2, d,e=2j_L+1,2j_R+1; coefficient per single CP component. -/
def aPlus (x:ℚ)(d e:ℕ):ℚ:=
  spinTrace d e*x*(48*x^4-40*((d:ℚ)^2+(e:ℚ)^2)*x^2+15*((d:ℚ)^2-(e:ℚ)^2)^2)/23040

def cPlus (x:ℚ)(d e:ℕ):ℚ:=
  spinTrace d e*x*(48*x^4-160*x^2-3*((d:ℚ)^4+(e:ℚ)^4)-
    10*(d:ℚ)^2*(e:ℚ)^2+40*((d:ℚ)^2+(e:ℚ)^2))/11520

def energyPlus (x:ℚ)(d e:ℕ):ℚ:=
  spinTrace d e*x*(6*x^4-20*x^2+11)/1440

/-- Exact reformulation of the linear-in-r_b ambiguity in the c proposal
(Appendix D). This is *not* an arbitrary-scheme freedom. -/
def cSlope (x:ℚ)(d e:ℕ):ℚ:=
  -spinTrace d e*x*(48*x^4+40*((d:ℚ)^2+(e:ℚ)^2-8)*x^2+
    3*((d:ℚ)^4+(e:ℚ)^4)+10*(d:ℚ)^2*(e:ℚ)^2-
    80*((d:ℚ)^2+(e:ℚ)^2)+336)/34560

def cPlusFamily (r_b x:ℚ)(d e:ℕ):ℚ:= cPlus x d e + (r_b+1)*cSlope x d e

abbrev Coeff:=ℚ→ℕ→ℕ→ℚ

def weightedMassive (k:Coeff)(p:ℚ)(r:Row):ℚ:=
  multiplicity p r*k (delta p r-2) r.dL r.dR

/-- For the massless p=2 gauge states the null representation has
Δ↦Δ+1, j_L↦j_L−1/2, j_R↦j_R−1/2. Statistics stays the same.
The identical SU(4) multiplicity multiplies both terms. -/
def weightedPhysical (k:Coeff)(p:ℕ)(r:Row):ℚ:=
  weightedMassive k p r -
  if p=2 ∧ r.gaugeAtTwo=true then
    multiplicity p r*k (delta p r-2+1) (r.dL-1) (r.dR-1)
  else 0

def levelCoeff (k:Coeff)(p:ℕ):ℚ:=
  ((rowsAt p).map (weightedPhysical k p)).sum

def genericCoeff (k:Coeff)(p:ℚ):ℚ:=
  ((fromTwo++fromThree++fromFour).map (weightedMassive k p)).sum

theorem spinTrace_cp (d e:ℕ):spinTrace d e=spinTrace e d:=by
  unfold spinTrace
  rw [Nat.add_comm d e]
  ring

theorem conjugate_a (x:ℚ)(d e:ℕ):aPlus x d e=aPlus x e d:=by
  unfold aPlus;rw [spinTrace_cp];ring

theorem conjugate_c (x:ℚ)(d e:ℕ):cPlus x d e=cPlus x e d:=by
  unfold cPlus;rw [spinTrace_cp];ring

theorem conjugate_energy (x:ℚ)(d e:ℕ):energyPlus x d e=energyPlus x e d:=by
  unfold energyPlus;rw [spinTrace_cp]

theorem massive_eq_generic (k:Coeff){p:ℕ}(hp:4≤p):
    levelCoeff k p=genericCoeff k p:=by
  have h:weightedPhysical k p=weightedMassive k p:=by
    funext r
    simp [weightedPhysical,show p≠2 by omega]
  simp only [levelCoeff,genericCoeff,tower_rows_ge_four hp,h]

/-- Independent p=2 massless graviton example: both ghost and physical
spin contributions enter before multiplying by singlet degeneracy. -/
theorem graviton_plus :
    aPlus 2 3 3-aPlus 3 2 2 = -(87:ℚ)/40 ∧
    cPlus 2 3 3-cPlus 3 2 2 = -(199:ℚ)/60:=by
  norm_num [aPlus,cPlus,spinTrace]

#print axioms massive_eq_generic
#print axioms graviton_plus
end AdS5CFT4.Moduli.KKWeyl
