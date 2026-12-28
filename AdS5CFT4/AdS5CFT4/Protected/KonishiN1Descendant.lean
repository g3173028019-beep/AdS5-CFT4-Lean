import AdS5CFT4.Protected.KonishiN1OddInterval

/-! True fourth exterior coefficient of the selected mixed chiral
long scalar-superfield two-point. For real scalar charge zero, the
superconformal form contains equal powers Q_{bar12}^{−Δ/2} and
Q_{bar21}^{−Δ/2}; on the mixed chiral slice one interval is ordinary
q, the other the actual interval above. This form and superspace
source convention are stated physical inputs, not consequences of
free-field Wick contractions. The degree-two inverse power Taylor
sum is exact because the nilpotent coordinate has cube zero. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Analytic
open scoped BigOperators

def wardTaylor(x:Fin 4→ℂ)(a:ℂ):G:=
  1+(-a) • nilpotent x+(a*(a+1)/2) • (nilpotent x*nilpotent x)
theorem ward_expansion(x:Fin 4→ℂ)(h:q x≠0)(a:ℂ):
    wardTaylor x a=1+(-4*Complex.I*a/q x) • W (slash x)+(16*a*(a-1)/q x) • top:=by
  unfold wardTaylor
  rw [nilpotent_sq x h]
  unfold nilpotent
  simp only [smul_add,smul_smul,←add_assoc,←add_smul]
  have E:(-a)*(4*Complex.I/q x)=-4*Complex.I*a/q x:=by ring
  rw [E,add_assoc,←add_smul]
  congr 1
  congr 1
  field_simp
  ring
theorem true_top_contraction(x:Fin 4→ℂ)(h:q x≠0)(a:ℂ):
    topRead (wardTaylor x a)=(16*a*(a-1)/q x) • (1:G):=by
  rw [ward_expansion x h a]
  simp only [topRead_add,topRead_smul,top_read_unit,top_read_W,read_top,smul_zero,add_zero,zero_add]
/-- In the convention D²=2 i_1 i_0 and D̄²=2 i_3 i_2 on this mixed
source slice, their composition is four times the actual top read.
At θ₁=barθ₂=0 the other supertranslation terms vanish at the source
evaluation. The separated descendant has squared position power
q^(−Δ−1), and its multiplicative norm relative to K is
16 Δ(Δ−2). No quantum chiral anomaly formula is assumed here. -/
def DbarDread(x:Fin 4→ℂ)(Δ:ℂ):G:=
  (4:ℂ) • topRead (wardTaylor x (Δ/2))
theorem descendant_read(x:Fin 4→ℂ)(h:q x≠0)(Δ:ℂ):
    DbarDread x Δ=(16*Δ*(Δ-2)/q x) • (1:G):=by
  unfold DbarDread
  rw [true_top_contraction x h,smul_smul]
  congr 1
  ring
theorem short_null(x:Fin 4→ℂ)(h:q x≠0):DbarDread x 2=0:=by
  rw [descendant_read x h];norm_num
theorem positive_long(Δ:ℝ)(h:2<Δ):0<16*Δ*(Δ-2):=by positivity
/-- The true real dimension shift γ has leading descendant norm
32γ, with exact second term 16γ²; no series truncation to the
short value is made before the norm is read. -/
lemma recombination(γ:ℝ):16*(2+γ)*(2+γ-2)=32*γ+16*γ^2:=by ring
#print axioms true_top_contraction
#print axioms descendant_read
#print axioms short_null
#print axioms recombination
end AdS5CFT4.Protected.KonishiN1
