"""Find approximate entropy multipliers; exact certificate replay uses no scientific libraries."""
from scipy.optimize import least_squares
import numpy as np
import json
from pathlib import Path
q=[2,3,5,7,11,13,17,19,23];C=4029639598/25970038185
alpha=np.array([1/((r+1)*(2*r+1)) for r in range(1,14)])
beta=np.array([C/(p-1) for p in q]);mask=np.array([[r<p<=2*r+1 for p in q] for r in range(1,14)])
def weights(theta):
    y=np.exp(np.append(theta,0));v=mask*y;return v/v.sum(axis=1,keepdims=True)
def residual(theta):return ((alpha@weights(theta)-beta)/beta)[:-1]
sol=least_squares(residual,np.zeros(8),xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=3000);assert np.max(np.abs(residual(sol.x)))<1e-9
v=weights(sol.x);H=-sum(alpha[i]*sum(p*np.log(p) for p in row if p>0) for i,row in enumerate(v));print('Entropic exponent',H,'minimum occupied edge',min((alpha[:,None]*v)[mask]));y=np.exp(np.append(sol.x,0));print(y)
Path('entropy-multipliers.json').write_text(json.dumps({str(p):format(w,'.12g') for p,w in zip(q,y)},indent=2))
