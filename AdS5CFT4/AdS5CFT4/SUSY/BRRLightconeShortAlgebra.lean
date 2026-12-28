import AdS5CFT4.SUSY.PositiveCrossingShortJets
/-! Literal protected BRR source Eq.(2.31), reorganized at the two
non-diagonal lightcone edges. For y→0 these combinations cancel all
negative powers before taking limits; the only new logarithmic jet is
(log(1−y)+y)/y². The source is unchanged from the historical physical
short function; no fitted boundary coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real

def shortB(q x y:ℝ):ℝ:=rcoef q x y+ncoef q x y/(x-y)
def shortC(q x y:ℝ):ℝ:=rcoef q y x-ncoef q y x/(x-y)

lemma actual_short_split(q x y:ℝ):shortOff q x y=
    mainA q x y+shortB q x y*log (1-x)+shortC q x y*log (1-y)+
      mainC q x y*log (1-x)*log (1-y):=by
  unfold shortOff shortB shortC singularN
  ring

def smallA(q x y:ℝ):ℝ:=
  ((-6*x^2+12*x-6)*y^3+
    (8*q*x^3-8*q*x^2-18*q*x+18*q+4*x^4-2*x^3+8*x^2-36*x+24)*y^2+
    (-16*q*x^3+34*q*x^2-18*q-8*x^4+4*x^3+20*x^2-12)*y+
    8*q*x^3-26*q*x^2+18*q*x+4*x^4-2*x^3-16*x^2+12*x)/
    (x*(1-x)^2*(x-y)*(1-y)^2)

def smallB(q x y:ℝ):ℝ:=
  ((4*x-6)*y^3+(8*q*x+18*q-2*x+24)*y^2+
    (-26*q*x-18*q-16*x-12)*y+18*q*x+12*x)/(x^2*(x-y)*(1-y)^2)

def smallC(q x y:ℝ):ℝ:=
  ((-8*q*x^3-10*q*x^2+54*q*x-36*q-4*x^4+2*x^3-8*x^2+36*x-24)*y+
    18*q*x^3-54*q*x^2+36*q*x+6*x^4-36*x^2+24*x)/(x*(1-x)^2*(x-y))

def smallD(q x:ℝ):ℝ:=12*(3*q+2)/x^2

theorem smallA_read(q x y:ℝ)(X:x≠0)(Y:y≠0)(U:1-x≠0)(V:1-y≠0)(W:x-y≠0):
    mainA q x y-y*shortC q x y=smallA q x y:=by
  unfold mainA shortC smallA rcoef ncoef P p0 p1 den
  field_simp [X,Y,U,V,W] <;> ring

theorem smallB_read(q x y:ℝ)(X:x≠0)(Y:y≠0)(V:1-y≠0)(W:x-y≠0):
    shortB q x y-y*mainC q x y=smallB q x y:=by
  unfold shortB smallB mainC rcoef ncoef P p0 p1 den
  field_simp [X,Y,V,W] <;> ring

theorem smallC_read(q x y:ℝ)(X:x≠0)(Y:y≠0)(U:1-x≠0)(W:x-y≠0):
    y^2*shortC q x y=smallC q x y:=by
  unfold shortC smallC rcoef ncoef P p0 p1 den
  field_simp [X,Y,U,W] <;> ring

theorem smallD_read(q x y:ℝ)(X:x≠0)(Y:y≠0):y^2*mainC q x y=smallD q x:=by
  unfold mainC smallD
  field_simp [X,Y] <;> ring

def shortLogRemainder(y:ℝ):ℝ:=(log (1-y)+y)/y^2

theorem actual_small_edge_source(q x y:ℝ)(X:x≠0)(Y:y≠0)(U:1-x≠0)(V:1-y≠0)(W:x-y≠0):
    shortOff q x y=smallA q x y+smallB q x y*log (1-x)+
      (smallC q x y+smallD q x*log (1-x))*shortLogRemainder y:=by
  rw [actual_short_split,←smallA_read q x y X Y U V W,←smallB_read q x y X Y V W,
    ←smallC_read q x y X Y U W,←smallD_read q x y X Y]
  unfold shortLogRemainder
  field_simp [Y]
  ring

lemma actual_small_edge_value(q x:ℝ)(X:x≠0)(U:1-x≠0):
    smallA q x 0+smallB q x 0*log (1-x)+(smallC q x 0+smallD q x*log (1-x))*(-1/2)=
      1+1/(1-x)^2+q/(1-x):=by
  unfold smallA smallB smallC smallD
  norm_num
  field_simp [X,U]
  ring

#print axioms smallA_read
#print axioms actual_small_edge_source
#print axioms actual_small_edge_value
end AdS5CFT4.SUSY.PositiveCrossing
