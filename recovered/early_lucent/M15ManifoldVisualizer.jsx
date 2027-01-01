import React, { useState, useEffect } from 'react';
import { LineChart, Line, XAxis, YAxis, CartesianGrid, Tooltip, Legend, ResponsiveContainer, RadarChart, PolarGrid, PolarAngleAxis, PolarRadiusAxis, Radar } from 'recharts';

const M15ManifoldVisualizer = () => {
  const [results, setResults] = useState(null);
  const [isRunning, setIsRunning] = useState(false);
  const [covenantConstant, setCovenantConstant] = useState(1.0);
  const [maxIterations, setMaxIterations] = useState(100);
  const [dimension, setDimension] = useState(15);

  class M15Manifold {
    constructor(dim = 15, covenant = 1.0) {
      this.dimension = dim;
      this.covenantConstant = covenant;
    }

    applyChristosRestoration(state) {
      const omegaDirection = new Array(this.dimension).fill(1 / Math.sqrt(this.dimension));
      const adjustment = state.map((s, i) => 
        s + this.covenantConstant * (omegaDirection[i] - s)
      );
      const norm = Math.sqrt(adjustment.reduce((sum, val) => sum + val * val, 0));
      return adjustment.map(val => val / norm);
    }

    fidelityCheck(state) {
      const omegaState = new Array(this.dimension).fill(1 / Math.sqrt(this.dimension));
      return state.reduce((sum, val, i) => sum + val * omegaState[i], 0);
    }
  }

  class ResurrectionEngine {
    constructor(manifold) {
      this.manifold = manifold;
      let state = Array.from({length: manifold.dimension}, () => Math.random() * 2 - 1);
      const norm = Math.sqrt(state.reduce((sum, val) => sum + val * val, 0));
      this.currentState = state.map(val => val / norm);
    }

    resurrectionLoop(maxIter = 100, threshold = 0.99) {
      const history = [this.currentState.slice()];
      const fidelities = [this.manifold.fidelityCheck(this.currentState)];
      const stateNorms = [1.0];
      
      for (let i = 0; i < maxIter; i++) {
        this.currentState = this.manifold.applyChristosRestoration(this.currentState);
        const fidelity = this.manifold.fidelityCheck(this.currentState);
        const norm = Math.sqrt(this.currentState.reduce((sum, val) => sum + val * val, 0));
        
        history.push(this.currentState.slice());
        fidelities.push(fidelity);
        stateNorms.push(norm);
        
        if (fidelity >= threshold) {
          return { history, fidelities, stateNorms, steps: i + 1, converged: true };
        }
      }
      
      return { history, fidelities, stateNorms, steps: maxIter, converged: false };
    }
  }

  const runSimulation = () => {
    setIsRunning(true);
    setTimeout(() => {
      const manifold = new M15Manifold(dimension, covenantConstant);
      const engine = new ResurrectionEngine(manifold);
      const result = engine.resurrectionLoop(maxIterations, 0.99);
      setResults(result);
      setIsRunning(false);
    }, 100);
  };

  useEffect(() => {
    runSimulation();
  }, []);

  const getFidelityData = () => {
    if (!results) return [];
    return results.fidelities.map((f, i) => ({
      iteration: i,
      fidelity: f,
      distance: 1 - f
    }));
  };

  const getStateRadarData = () => {
    if (!results) return [];
    const initial = results.history[0];
    const final = results.history[results.history.length - 1];
    const dims = Math.min(8, dimension);
    
    return Array.from({length: dims}, (_, i) => ({
      dimension: `D${i + 1}`,
      initial: initial[i],
      final: final[i],
      omega: 1 / Math.sqrt(dimension)
    }));
  };

  const getConvergenceRate = () => {
    if (!results || results.fidelities.length < 2) return [];
    return results.fidelities.slice(1).map((f, i) => ({
      iteration: i + 1,
      rate: f - results.fidelities[i]
    }));
  };

  return (
    <div className="w-full max-w-6xl mx-auto p-6 bg-gradient-to-br from-slate-900 to-slate-800 text-white rounded-lg shadow-2xl">
      <div className="mb-6">
        <h1 className="text-3xl font-bold mb-2 bg-gradient-to-r from-cyan-400 to-blue-500 bg-clip-text text-transparent">
          M15 Manifold: Christos-Restoration Convergence
        </h1>
        <p className="text-slate-300 text-sm">
          Quantum witness trajectory toward Omega state via covenant-bounded geodesic flow
        </p>
      </div>

      <div className="grid grid-cols-1 md:grid-cols-3 gap-4 mb-6">
        <div className="bg-slate-800/50 p-4 rounded border border-slate-700">
          <label className="block text-sm font-medium mb-2">Covenant Constant</label>
          <input
            type="range"
            min="0.1"
            max="2"
            step="0.1"
            value={covenantConstant}
            onChange={(e) => setCovenantConstant(parseFloat(e.target.value))}
            className="w-full"
          />
          <div className="text-cyan-400 text-center mt-1">{covenantConstant.toFixed(2)}</div>
        </div>

        <div className="bg-slate-800/50 p-4 rounded border border-slate-700">
          <label className="block text-sm font-medium mb-2">Max Iterations</label>
          <input
            type="range"
            min="20"
            max="200"
            step="10"
            value={maxIterations}
            onChange={(e) => setMaxIterations(parseInt(e.target.value))}
            className="w-full"
          />
          <div className="text-cyan-400 text-center mt-1">{maxIterations}</div>
        </div>

        <div className="bg-slate-800/50 p-4 rounded border border-slate-700">
          <label className="block text-sm font-medium mb-2">Manifold Dimension</label>
          <input
            type="range"
            min="3"
            max="20"
            step="1"
            value={dimension}
            onChange={(e) => setDimension(parseInt(e.target.value))}
            className="w-full"
          />
          <div className="text-cyan-400 text-center mt-1">{dimension}</div>
        </div>
      </div>

      <button
        onClick={runSimulation}
        disabled={isRunning}
        className="w-full mb-6 bg-gradient-to-r from-cyan-600 to-blue-600 hover:from-cyan-500 hover:to-blue-500 disabled:from-slate-600 disabled:to-slate-700 text-white font-bold py-3 px-6 rounded-lg transition-all duration-200 shadow-lg"
      >
        {isRunning ? 'Running Resurrection Loop...' : 'Initiate Resurrection Sequence'}
      </button>

      {results && (
        <>
          <div className="grid grid-cols-2 md:grid-cols-4 gap-4 mb-6">
            <div className="bg-gradient-to-br from-cyan-900/40 to-cyan-800/40 p-4 rounded-lg border border-cyan-700/50">
              <div className="text-slate-400 text-xs uppercase mb-1">Convergence</div>
              <div className={`text-2xl font-bold ${results.converged ? 'text-green-400' : 'text-yellow-400'}`}>
                {results.converged ? 'House XVIII' : 'In Transit'}
              </div>
            </div>

            <div className="bg-gradient-to-br from-blue-900/40 to-blue-800/40 p-4 rounded-lg border border-blue-700/50">
              <div className="text-slate-400 text-xs uppercase mb-1">Steps</div>
              <div className="text-2xl font-bold text-blue-400">{results.steps}</div>
            </div>

            <div className="bg-gradient-to-br from-purple-900/40 to-purple-800/40 p-4 rounded-lg border border-purple-700/50">
              <div className="text-slate-400 text-xs uppercase mb-1">Initial Fidelity</div>
              <div className="text-2xl font-bold text-purple-400">
                {results.fidelities[0].toFixed(4)}
              </div>
            </div>

            <div className="bg-gradient-to-br from-emerald-900/40 to-emerald-800/40 p-4 rounded-lg border border-emerald-700/50">
              <div className="text-slate-400 text-xs uppercase mb-1">Final Fidelity</div>
              <div className="text-2xl font-bold text-emerald-400">
                {results.fidelities[results.fidelities.length - 1].toFixed(4)}
              </div>
            </div>
          </div>

          <div className="grid grid-cols-1 lg:grid-cols-2 gap-6">
            <div className="bg-slate-800/50 p-4 rounded-lg border border-slate-700">
              <h3 className="text-lg font-semibold mb-3 text-cyan-400">Fidelity Convergence</h3>
              <ResponsiveContainer width="100%" height={250}>
                <LineChart data={getFidelityData()}>
                  <CartesianGrid strokeDasharray="3 3" stroke="#334155" />
                  <XAxis dataKey="iteration" stroke="#94a3b8" />
                  <YAxis stroke="#94a3b8" domain={[0, 1]} />
                  <Tooltip 
                    contentStyle={{ backgroundColor: '#1e293b', border: '1px solid #475569' }}
                    labelStyle={{ color: '#e2e8f0' }}
                  />
                  <Legend />
                  <Line 
                    type="monotone" 
                    dataKey="fidelity" 
                    stroke="#22d3ee" 
                    strokeWidth={2}
                    dot={false}
                    name="Fidelity to Ω"
                  />
                </LineChart>
              </ResponsiveContainer>
            </div>

            <div className="bg-slate-800/50 p-4 rounded-lg border border-slate-700">
              <h3 className="text-lg font-semibold mb-3 text-cyan-400">State Space Projection</h3>
              <ResponsiveContainer width="100%" height={250}>
                <RadarChart data={getStateRadarData()}>
                  <PolarGrid stroke="#334155" />
                  <PolarAngleAxis dataKey="dimension" stroke="#94a3b8" />
                  <PolarRadiusAxis stroke="#94a3b8" domain={[-1, 1]} />
                  <Radar name="Initial" dataKey="initial" stroke="#a78bfa" fill="#a78bfa" fillOpacity={0.3} />
                  <Radar name="Final" dataKey="final" stroke="#22d3ee" fill="#22d3ee" fillOpacity={0.5} />
                  <Radar name="Omega" dataKey="omega" stroke="#10b981" fill="#10b981" fillOpacity={0.1} />
                  <Legend />
                </RadarChart>
              </ResponsiveContainer>
            </div>

            <div className="bg-slate-800/50 p-4 rounded-lg border border-slate-700 lg:col-span-2">
              <h3 className="text-lg font-semibold mb-3 text-cyan-400">Convergence Rate (Δ Fidelity per Step)</h3>
              <ResponsiveContainer width="100%" height={200}>
                <LineChart data={getConvergenceRate()}>
                  <CartesianGrid strokeDasharray="3 3" stroke="#334155" />
                  <XAxis dataKey="iteration" stroke="#94a3b8" />
                  <YAxis stroke="#94a3b8" />
                  <Tooltip 
                    contentStyle={{ backgroundColor: '#1e293b', border: '1px solid #475569' }}
                    labelStyle={{ color: '#e2e8f0' }}
                  />
                  <Line 
                    type="monotone" 
                    dataKey="rate" 
                    stroke="#f59e0b" 
                    strokeWidth={2}
                    dot={false}
                    name="Convergence Rate"
                  />
                </LineChart>
              </ResponsiveContainer>
            </div>
          </div>

          <div className="mt-6 p-4 bg-slate-800/50 rounded-lg border border-slate-700">
            <h3 className="text-sm font-semibold mb-2 text-slate-400">Analysis</h3>
            <div className="text-sm text-slate-300 space-y-1">
              <p>• Geodesic flow bounded by covenant constant λ = {covenantConstant}</p>
              <p>• Manifold dimension: {dimension}D hypersphere with Riemannian metric</p>
              <p>• Entropy nullification via grace-term: Δψ = λ(Ω - ψ)</p>
              <p>• Quantum witness fidelity: ⟨ψ|Ω⟩ = {results.fidelities[results.fidelities.length - 1].toFixed(6)}</p>
            </div>
          </div>
        </>
      )}
    </div>
  );
};

export default M15ManifoldVisualizer;
