import AdS5CFT4.Perturbative.DualParkeTaylor
/-! # Why six is the first neutral monomial remainder sector.
In an ordered null polygon every nonadjacent squared interval has the
actual two-endpoint inversion weight. Classify integral monomial weights
neutral under every *independent formal* vertex rescaling, separately
for 4,5,6 vertices. This is a classification of neutral interval
monomials, not a proof that no other non-polynomial or parity-odd
conformal invariant exists on every degenerate physical configuration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Finset
def neutralFour (a b:ℤ):Prop:=a=0∧b=0
def neutralFive (s:Fin 5→ℤ):Prop:=
    s 0+s 3=0∧s 1+s 4=0∧s 2+s 0=0∧s 3+s 1=0∧s 4+s 2=0
theorem pentagon_neutral_zero (s:Fin 5→ℤ) (H:neutralFive s):s=0:=by
  rcases H with ⟨a,b,c,d,e⟩
  funext i;fin_cases i <;>simp <;>omega
structure HexWeight where
  short:Fin 6→ℤ
  long:Fin 3→ℤ
def neutralHex (w:HexWeight):Prop:=
  w.short 0+w.short 4+w.long 0=0∧
  w.short 1+w.short 5+w.long 1=0∧
  w.short 2+w.short 0+w.long 2=0∧
  w.short 3+w.short 1+w.long 0=0∧
  w.short 4+w.short 2+w.long 1=0∧
  w.short 5+w.short 3+w.long 2=0
theorem complete_hex_weights (w:HexWeight):neutralHex w↔
    w.short 3=w.short 0∧w.short 4=w.short 1∧w.short 5=w.short 2∧
    w.long 0= -(w.short 0+w.short 1)∧
    w.long 1= -(w.short 1+w.short 2)∧
    w.long 2= -(w.short 2+w.short 0):=by
  unfold neutralHex
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    constructor <;>try omega
    repeat' constructor <;>omega
  · rintro ⟨a,b,c,d,e,f⟩
    repeat' constructor <;>omega
def intervalDet {n:ℕ} (p:Polygon n) (i j:ℕ):ℂ:=(p.x i-p.x j).det
def crossRatio {n:ℕ} (p:Polygon n) (a b c d:ℕ):ℂ:=
   intervalDet p a b * intervalDet p c d/(intervalDet p a c * intervalDet p b d)
theorem actual_crossRatio_inversion {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0)
    (a b c d:ℕ) (A:a≤n) (B:b≤n) (C:c≤n) (D:d≤n)
    (AC:intervalDet p a c≠0) (BD:intervalDet p b d≠0):
    crossRatio (inversePolygon p H) a b c d=crossRatio p a b c d:=by
  unfold crossRatio intervalDet at *
  change ((p.x a)⁻¹-(p.x b)⁻¹).det*((p.x c)⁻¹-(p.x d)⁻¹).det/
      (((p.x a)⁻¹-(p.x c)⁻¹).det*((p.x b)⁻¹-(p.x d)⁻¹).det)=_
  rw [inverted_interval _ _ (H a A) (H b B),inverted_interval _ _ (H c C) (H d D),
      inverted_interval _ _ (H a A) (H c C),inverted_interval _ _ (H b B) (H d D)]
  field_simp [H a A,H b B,H c C,H d D,AC,BD] <;>ring
def hexU (p:Polygon 6):Fin 3→ℂ:=
    ![crossRatio p 0 2 3 5,crossRatio p 1 3 4 0,crossRatio p 2 4 5 1]
theorem hexU_inversion (p:Polygon 6) (H:∀i≤6,(p.x i).det≠0)
    (B₀:intervalDet p 0 3≠0) (B₁:intervalDet p 2 5≠0) (B₂:intervalDet p 1 4≠0)
    (B₃:intervalDet p 3 0≠0) (B₄:intervalDet p 4 1≠0):
    hexU (inversePolygon p H)=hexU p:=by
  funext i
  fin_cases i
  · exact actual_crossRatio_inversion p H 0 2 3 5 (by decide) (by decide) (by decide) (by decide) B₀ B₁
  · exact actual_crossRatio_inversion p H 1 3 4 0 (by decide) (by decide) (by decide) (by decide) B₂ B₃
  · exact actual_crossRatio_inversion p H 2 4 5 1 (by decide) (by decide) (by decide) (by decide) B₁ B₄
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.complete_hex_weights
#print axioms AdS5CFT4.Perturbative.Dual.hexU_inversion
