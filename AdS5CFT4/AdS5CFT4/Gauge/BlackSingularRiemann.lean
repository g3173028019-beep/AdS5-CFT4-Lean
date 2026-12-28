import AdS5CFT4.Moduli.D3GlobalRicci
/-! Actual Schwarzschild-AdS5 ingoing geometry including its
interior. Use the already checked round quaternion frame Koszul
connection and ordinary radial derivative. No exterior f>0
assumption is needed. Original non-coordinate bracket term is
retained in Riemann, not a constant assigned to the sphere. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real Filter
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
def actualR(F:ℝ→ℝ)(u:ℝ)(k i a b:Ix):ℝ:=
  coordPartial a (fun t=>roundConnection F t k b i) u-
  coordPartial b (fun t=>roundConnection F t k a i) u+
  sum5 (fun l=>roundConnection F u k a l*roundConnection F u l b i-
    roundConnection F u k b l*roundConnection F u l a i-
    bracketCoeff l a b*roundConnection F u k l i)
def conn(u f df:ℝ)(k i j:Ix):ℝ:=symbols 1 u f df k i j+angular k i j
def D(u f df ddf:ℝ)(a k i j:Ix):ℝ:=
  if a=r then symbolsJet 1 u f df ddf k i j else 0
def R(u f df ddf:ℝ)(k i a b:Ix):ℝ:=
  D u f df ddf a k b i-D u f df ddf b k a i+
  sum5 (fun l=>conn u f df k a l*conn u f df l b i-
    conn u f df k b l*conn u f df l a i-bracketCoeff l a b*conn u f df k l i)
theorem actual_curvature {F W:ℝ→ℝ}{u dd:ℝ}(hu:0<u)
    (hF:∀t>0,HasDerivAt F (W t) t)(hW:HasDerivAt W dd u)(k i a b:Ix):
    actualR F u k i a b=R u (F u) (W u) dd k i a b:=by
  unfold actualR R D conn coordPartial
  simp only [round_derivative hu hF hW,round_components hu (hF _ hu)]
def along(i:Fin 3):Ix:=![v,r,x 0] i
def expected(u f df:ℝ)(i j:Fin 3):ℝ:=
  ![![f*df/(2*u),-df/(2*u),0],![-df/(2*u),0,0],![0,0,1-f]] i j

def block(u f df ddf:ℝ)(s t:Fin 2)(i j:Fin 3):ℝ:=
  R u f df ddf (x (if s=0 then 1 else 2)) (along i)
    (x (if t=0 then 1 else 2)) (along j)
theorem actual_transverse_same {u:ℝ}(hu:0<u)(f df ddf:ℝ)(s:Fin 2)(i j:Fin 3):
    block u f df ddf s s i j=expected u f df i j:=by
  fin_cases s <;>fin_cases i <;>fin_cases j <;>
    norm_num [block,expected,along,R,conn,D,sum5,symbols,symbolsJet,bracketCoeff,angular,
      Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps] <;>try field_simp [hu.ne'] <;>ring
theorem actual_transverse_cross {u:ℝ}(hu:0<u)(f df ddf:ℝ)(s t:Fin 2)(h:s≠t)(i j:Fin 3):
    block u f df ddf s t i j=0:=by
  fin_cases s <;>fin_cases t <;>try contradiction
  all_goals fin_cases i <;>fin_cases j <;>
    norm_num [block,along,R,conn,D,sum5,symbols,symbolsJet,bracketCoeff,angular,
      Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps] <;>try field_simp [hu.ne'] <;>ring
#print axioms actual_curvature
#print axioms actual_transverse_same
#print axioms actual_transverse_cross
end AdS5CFT4.Gauge.BlackSingular
